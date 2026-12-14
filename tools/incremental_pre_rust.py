#!/usr/bin/env python3
"""Reuse complete, source-bound Lean suite receipts from trusted prior runs.

Development reuse only. Never import cached project oleans, rewrite an original
receipt, reuse a failed suite, or promote an L4 gate. The source artifact is
read-only; the current run's normal collector still validates every receipt.
"""
from __future__ import annotations

import argparse
import ast
import copy
import functools
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path
from urllib.parse import urlencode

from . import hosted_pre_rust as hosted
from . import manage_development_artifacts as artifacts

ROOT = hosted.ROOT
SIDE = 'reuse.json'
WORKFLOW_PATH = hosted.WORKFLOW.as_posix()
DRIVER_PATH = hosted.DRIVER.as_posix()
# These global inventory/review files are revalidated for the current checkout.
# Their per-suite consequences (fixtures, closure, theorem names, exact queries)
# are compared in full below. No Lean source or execution-helper hash is omitted.
REVIEW_ONLY = {hosted.pre.REGISTRY.as_posix(), hosted.acceptance.MANIFEST.as_posix()}
REUSE_POLICY = 1
MAX_RUNS = 20
ERRORS = (OSError, ValueError, KeyError, TypeError, AttributeError,
          subprocess.SubprocessError, zipfile.BadZipFile)
MODE_HEADER = '''    inputs:
      mode:
        description: Verification mode (incremental reuses unchanged passing suites)
        type: choice
        options: [incremental, full]
        default: incremental
'''


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':')).encode('utf-8')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


@functools.lru_cache(maxsize=4096)
def historical(commit, path):
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('invalid historical commit')
    # All paths originate from the exact current plan's keys.
    return subprocess.check_output(['git', 'show', f'{commit}:{path}'], cwd=ROOT, timeout=30)


def require_ancestor(old, new):
    if not all(re.fullmatch(r'[0-9a-f]{40}', x) for x in (old, new)):
        raise ValueError('invalid commit identity')
    result = subprocess.run(['git', 'merge-base', '--is-ancestor', old, new],
                            cwd=ROOT, capture_output=True, timeout=30)
    if result.returncode:
        raise ValueError('origin is not an available ancestor of the current commit')


def driver_profile(raw):
    """Exact AST of execution/planning code; ignore only collector and suite additions.

    This permits the Round 93 -> 94 collector-only change and future independent
    suites. Existing generators, inputs and output queries remain hash-bound by
    the plan. A changed execution function, axiom policy or helper invalidates
    the receipt. New top-level execution statements are never ignored.
    """
    nodes = ast.parse(raw.decode('utf-8')).body
    selected, imports = [], []
    for i, node in enumerate(nodes):
        if i == 0 and isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
            continue
        if isinstance(node, ast.FunctionDef) and node.name in {'collect', 'verify_report', 'verify_report_context', 'main'}:
            continue
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in {'REFERENCES', 'SUITES'}:
            # The actual selected suite plan is independently reconstructed.
            # Require the established literal suite-inventory shape.
            if node.targets[0].id == 'REFERENCES' and not isinstance(node.value, ast.Dict):
                raise ValueError('unexpected suite inventory shape')
            if node.targets[0].id == 'SUITES' and ast.unparse(node.value) != '(*REGISTERED, *REFERENCES)':
                raise ValueError('unexpected suite selection shape')
            continue
        if isinstance(node, ast.ImportFrom) and node.level == 1:
            imports.append(node)
            continue
        selected.append(node)
    # Ignore additive suite-generator imports only when unused by all of the
    # retained execution/planning code. Existing referenced imports are bound.
    names = {n.id for root in selected for n in ast.walk(root) if isinstance(n, ast.Name)}
    for node in imports:
        aliases = [a for a in node.names if (a.asname or a.name) in names or a.name == '*']
        if aliases:
            selected.append(ast.ImportFrom(module=node.module, names=aliases, level=node.level))
    return [ast.dump(node, include_attributes=False) for node in selected]


def workflow_profile(raw):
    """Compare the actual Lean job execution settings, not artifact transport.

    The workflow uses a fixed, deliberately conservative text shape. An unknown
    edit to the execution job/header is a cache miss, not a permissive parse.
    """
    text = raw.decode('utf-8')
    header, sep, jobs = text.partition('\njobs:\n')
    if not sep:
        raise ValueError('unsupported workflow structure')
    header = (header + '\n').replace(MODE_HEADER, '').replace('  actions: read\n', '')
    matches = list(re.finditer(r'(?m)^  ([A-Za-z0-9_-]+):\s*$', jobs))
    matches = [m for m in matches if m.group(0).strip() == m.group(1) + ':']
    starts = [i for i, m in enumerate(matches) if m.group(1) == 'pre-rust']
    if len(starts) != 1:
        raise ValueError('missing or ambiguous Lean execution job')
    i = starts[0]
    block = jobs[matches[i].start(): matches[i+1].start() if i+1 < len(matches) else len(jobs)]
    # Only the inline list changes when adding an independent suite.
    block, count = re.subn(r'(?m)^        suite: \[[^\n]*\]$', '        suite: <suite-plan>', block)
    if count != 1:
        raise ValueError('unsupported matrix shape')
    block = block.replace('          fetch-depth: 0\n', '')
    block = block.replace("        if: steps.reuse.outputs.reused != 'true'\n", '')
    block = block.replace("        if: steps.reuse.outcome != 'success' || steps.reuse.outputs.reused != 'true'\n", '')
    # The reuse step does not run Lean. The validator independently checks all
    # reused evidence; full mode still uses exactly the fresh execution path.
    block = re.sub(r'(?ms)^      - name: Reuse an unchanged successful Lean suite\n.*?(?=^      - )', '', block, count=1)
    block = block.replace("      - name: Discard incomplete reuse staging\n        if: steps.reuse.outcome != 'success'\n        run: rm -rf verification/local/hosted\n", '')
    return header, block.rstrip()


def profile(plan, commit=None):
    result = copy.deepcopy(plan)
    hashes = result['source_sha256']
    required = {DRIVER_PATH, WORKFLOW_PATH, *REVIEW_ONLY}
    if not required <= hashes.keys():
        raise ValueError('missing source context inputs')
    if commit is None:
        get = lambda path: (ROOT / path).read_bytes()
    else:
        get = lambda path: historical(commit, path)
    # Verify all historical source hashes against the immutable Git object,
    # including the review-only files, before removing aggregate hashes.
    for path, digest in hashes.items():
        if sha(get(path)) != digest:
            raise ValueError('source context hash mismatch: ' + path)
    result['driver_execution'] = driver_profile(get(DRIVER_PATH))
    result['workflow_execution'] = workflow_profile(get(WORKFLOW_PATH))
    for path in required:
        del hashes[path]
    result['pins'] = hosted.expected_toolchain()
    result['policy'] = REUSE_POLICY
    return result


def fingerprint(plan, commit=None):
    return sha(canonical(profile(plan, commit)))


class GitHubHistory:
    """Only read artifacts of this repository, workflow and trusted branch."""
    def __init__(self):
        self.repo = os.environ['GITHUB_REPOSITORY']
        self.repo_id = int(os.environ['GITHUB_REPOSITORY_ID'])
        self.branch = os.environ['GITHUB_REF_NAME']
        self.run_id = os.environ['GITHUB_RUN_ID']
        if (not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', self.repo)
                or not self.run_id.isdecimal() or os.environ.get('GITHUB_EVENT_NAME') != 'workflow_dispatch'
                or os.environ.get('GITHUB_REF_TYPE') != 'branch'):
            raise ValueError('unsupported incremental verification context')
        self.workflow_id = self.run(self.run_id)['workflow_id']

    def api(self, endpoint):
        return json.loads(subprocess.check_output(['gh', 'api', f'repos/{self.repo}/{endpoint}'], timeout=60))

    @functools.lru_cache(maxsize=128)
    def run(self, run_id):
        if not str(run_id).isdecimal():
            raise ValueError('invalid historical run ID')
        return self.api(f'actions/runs/{run_id}')

    def require_run(self, identity, current):
        run = self.run(identity['run_id'])
        if (str(run['id']) != identity['run_id'] or identity['run_id'] == current['run_id']
                or run['head_sha'] != identity['commit'] or run['workflow_id'] != self.workflow_id
                or run['head_branch'] != self.branch or run['event'] != 'workflow_dispatch'
                or run['status'] != 'completed' or run['conclusion'] not in ('success', 'failure')
                or run['repository']['id'] != self.repo_id or run['head_repository']['id'] != self.repo_id
                or type(identity['attempt']) is not int or not 1 <= identity['attempt'] <= run['run_attempt']):
            raise ValueError('untrusted or incomplete historical workflow run')
        require_ancestor(identity['commit'], current['commit'])
        return run

    def candidates(self, current):
        query = urlencode({'event': 'workflow_dispatch', 'status': 'completed',
                           'branch': self.branch, 'per_page': MAX_RUNS})
        rows = self.api(f'actions/workflows/development-audit.yml/runs?{query}')['workflow_runs']
        for run in rows[:MAX_RUNS]:
            identity = {'commit': run['head_sha'], 'run_id': str(run['id']), 'attempt': run['run_attempt']}
            try:
                self.require_run(identity, current)
                rows = self.api(f"actions/runs/{identity['run_id']}/artifacts?per_page=100")['artifacts']
                # Prefer the newest combined artifact, including incomplete
                # runs: a failed suite in the latest evidence must be replayed.
                for attempt in range(identity['attempt'], 0, -1):
                    ctx = {**identity, 'attempt': attempt}
                    matches = [a for a in rows if a['name'] == artifacts.combined_name(ctx) and not a['expired']]
                    if len(matches) == 1:
                        yield ctx, self.source(matches[0], ctx)
                        break
                    if len(matches) > 1:
                        raise ValueError('ambiguous prior combined archive')
            except ERRORS as exc:
                print(f'Prior run {identity["run_id"]} not reusable: {exc}', flush=True)

    def source(self, row, identity):
        run = row['workflow_run']
        if (type(row['id']) is not int or row['id'] <= 0 or row['expired']
                or row['name'] != artifacts.combined_name(identity)
                or str(run['id']) != identity['run_id'] or run['head_sha'] != identity['commit']
                or run['repository_id'] != self.repo_id or run['head_repository_id'] != self.repo_id
                or not re.fullmatch(r'sha256:[0-9a-f]{64}', row['digest'])):
            raise ValueError('untrusted combined artifact metadata')
        return {'identity': identity, 'artifact_id': row['id'], 'digest': row['digest']}

    def extract(self, source, directory, current):
        self.require_run(source['identity'], current)
        row = self.api(f"actions/artifacts/{source['artifact_id']}")
        if self.source(row, source['identity']) != source:
            raise ValueError('source archive metadata changed')
        archive = directory.parent / (directory.name + '.zip')
        artifacts.fetch(self, row, archive)
        if archive.stat().st_size != row['size_in_bytes']:
            raise ValueError('source archive byte count mismatch')
        artifacts.extract_checked(archive, directory)
        return artifacts.verify_bundle(directory, source['identity'])

    def download(self, artifact_id, path):
        # Bounded by the surrounding workflow step; never mutate source artifacts.
        artifacts.retry_read(lambda: artifacts.gh_download(self.repo, artifact_id, path),
                             f'Prior artifact {artifact_id}')


def receipt_path(directory, identity, suite):
    return directory / 'pre-rust-receipts' / f"AxiomInfer-pre-rust-{identity['run_id']}-{suite}"


def original_inventory(directory):
    return {k: v for k, v in artifacts.inventory(directory).items() if k != SIDE}


def validate_original(suite, directory, current, api, registry=None):
    report = read(directory / 'report.json')
    origin = report['identity']
    api.require_run(origin, current)
    now, texts, axioms = hosted.make_plan(suite, registry)
    old = report['plan']
    if set(old['source_sha256']) != set(now['source_sha256']):
        raise ValueError('suite input inventory changed')
    old_fp = fingerprint(old, origin['commit'])
    if old_fp != fingerprint(now):
        raise ValueError('suite fingerprint changed; replay required')
    # Check every original module, guard, log and axiom query with the existing
    # strict verifier. No rewriting the original plan or identity on disk.
    result = hosted.verify_report_context(suite, directory, origin, (old, texts, axioms))
    if result['status'] != 'passed':
        raise ValueError('historical suite was not completely successful')
    return result, origin, old_fp


def candidate(suite, directory, baseline, current, api, registry=None):
    result, origin, fp = validate_original(suite, directory, current, api, registry)
    require_ancestor(origin['commit'], baseline['commit'])
    if origin['run_id'] == baseline['run_id']:
        if origin['commit'] != baseline['commit'] or origin['attempt'] > baseline['attempt'] or (directory / SIDE).exists():
            raise ValueError('baseline receipt origin mismatch')
    else:
        previous = read(directory / SIDE)
        validate_sidecar(previous, baseline, origin, fp, directory)
    return result, origin, fp


def validate_sidecar(side, current, origin, fp, directory):
    seen = side['reused_in']
    if (side['schema_version'] != REUSE_POLICY or side['origin'] != origin
            or seen['commit'] != current['commit'] or seen['run_id'] != current['run_id']
            or type(seen['attempt']) is not int or not 1 <= seen['attempt'] <= current['attempt']
            or side['fingerprint'] != fp or side['report_sha256'] != hosted.digest(directory / 'report.json')):
        raise ValueError('reused receipt provenance mismatch')


def try_reuse(suite, out, current, api, registry=None):
    """Use latest available trusted archive; a failed/changed suite is a miss."""
    if out.exists():
        raise ValueError('refusing to overwrite an existing suite directory')
    for baseline, source in api.candidates(current):
        with tempfile.TemporaryDirectory(prefix='axiominfer-incremental-') as tmp:
            directory = Path(tmp) / 'bundle'
            try:
                api.extract(source, directory, current)
            except ERRORS as exc:
                print(f'Previous archive unavailable or invalid: {exc}', flush=True)
                continue
            src = receipt_path(directory, baseline, suite)
            try:
                _, origin, fp = candidate(suite, src, baseline, current, api, registry)
            except ERRORS as exc:
                print(f'{suite}: fresh replay required: {exc}', flush=True)
                return False
            try:
                shutil.copytree(src, out)
                hosted.write(out / SIDE, {'schema_version': REUSE_POLICY, 'origin': origin,
                    'reused_in': current, 'source_bundle': source, 'fingerprint': fp,
                    'report_sha256': hosted.digest(out / 'report.json')})
            except BaseException:
                shutil.rmtree(out, ignore_errors=True)
                raise
            print(f'{suite}: REUSED original run {origin["run_id"]} attempt {origin["attempt"]} commit {origin["commit"]}', flush=True)
            return True
    print(f'{suite}: no trusted previous archive; fresh replay required', flush=True)
    return False


# The collector downloads each referenced source archive at most once. It
# rechecks the digest and bundle inventory, then compares every original
# receipt file to the actual archived bytes (never trusts a reuse flag alone).
@functools.lru_cache(maxsize=32)
def source_inventory(api, source_json, current_json):
    source, current = json.loads(source_json), json.loads(current_json)
    with tempfile.TemporaryDirectory(prefix='axiominfer-source-') as tmp:
        directory = Path(tmp) / 'bundle'
        api.extract(source, directory, current)
        return {s: original_inventory(receipt_path(directory, source['identity'], s))
                for s in hosted.SUITES if receipt_path(directory, source['identity'], s).is_dir()}


@functools.lru_cache(maxsize=1)
def history_api():
    return GitHubHistory()


def verify_current(suite, directory, current, registry=None, api=None):
    if not (directory / SIDE).exists():
        result = hosted.verify_report(suite, directory, current, registry)
        return {**result, 'execution': 'fresh', 'origin': read(directory / 'report.json')['identity']}
    if os.environ.get('AUDIT_MODE') == 'full':
        raise ValueError('full audit forbids cross-run reuse')
    api = history_api() if api is None else api
    side = read(directory / SIDE)
    result, origin, fp = validate_original(suite, directory, current, api, registry)
    validate_sidecar(side, current, origin, fp, directory)
    source = side['source_bundle']
    require_ancestor(origin['commit'], source['identity']['commit'])
    inventory = source_inventory(api, canonical(source), canonical(current))
    if inventory.get(suite) != original_inventory(directory):
        raise ValueError('reused files differ from original archived receipt')
    return {**result, 'execution': 'reused', 'origin': origin,
            'source_bundle': source, 'fingerprint': fp}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--suite', choices=hosted.SUITES, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--mode', choices=('incremental', 'full'), default='incremental')
    args = parser.parse_args()
    reused = False
    if args.mode == 'incremental':
        try:
            reused = try_reuse(args.suite, args.out, hosted.identity(), history_api())
        except ERRORS as exc:
            print(f'Incremental lookup failed safely; fresh replay required: {exc}', flush=True)
    else:
        print('Full audit requested: no cross-run reuse', flush=True)
    # Failure to obtain reusable evidence is not a failure of the fresh job.
    # A missing output also takes the fresh path in Actions.
    with Path(os.environ['GITHUB_OUTPUT']).open('a', encoding='utf-8') as stream:
        stream.write('reused=' + str(reused).lower() + '\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

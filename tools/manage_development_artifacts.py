#!/usr/bin/env python3
"""Collect, recover and safely retire artifacts of this exact development run.

Only delete inputs after the new ZIP was uploaded, downloaded again by its
immutable artifact ID, and matched to both the local manifest and every input.
An incomplete mathematical audit is not an incomplete artifact transfer.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import stat
import subprocess
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

from . import hosted_pre_rust as hosted
from .verify_proof_artifact import gh_download, retry_read

FOLDERS = ('pre-rust-receipts', 'provider-receipts', 'regression-receipts')
INVENTORY_FOLDERS = ('pre-rust-summary', *FOLDERS, 'history')
PREFIX = 'zip-AxiomInfer-development-evidence-'


def combined_name(current):
    return f"{PREFIX}{current['run_id']}-{current['attempt']}"


def classify(name, current):
    run, commit, attempt = current['run_id'], current['commit'], current['attempt']
    if name in {f'AxiomInfer-pre-rust-{run}-{suite}' for suite in hosted.SUITES}:
        return 'pre-rust-receipts', 0
    for prefix, folder in (
        (f'AxiomInfer-rm-gaussian-provider-audit-{commit}-{run}-', 'provider-receipts'),
        (f'AxiomInfer-regression-{run}-', 'regression-receipts'),
        (f'{PREFIX}{run}-', 'previous'),
    ):
        match = re.fullmatch(re.escape(prefix) + r'([1-9][0-9]*)', name)
        if match and 1 <= int(match[1]) <= attempt:
            return folder, int(match[1])
    return None


def inventory(directory):
    files = {}
    for path in sorted(directory.rglob('*')):
        if path.is_symlink():
            raise ValueError(f'symlink in evidence: {path}')
        if path.is_file():
            files[path.relative_to(directory).as_posix()] = {
                'sha256': hosted.digest(path), 'bytes': path.stat().st_size}
    return files


def extract_checked(archive, directory):
    directory.mkdir(parents=True, exist_ok=False)
    names = set()
    with zipfile.ZipFile(archive) as source:
        for entry in source.infolist():
            path = PurePosixPath(entry.filename)
            if (not path.parts or path.is_absolute() or '..' in path.parts
                    or '\\' in entry.filename or ':' in entry.filename
                    or stat.S_ISLNK(entry.external_attr >> 16)
                    or path in names):
                raise ValueError(f'unsafe or duplicate artifact ZIP entry: {entry.filename}')
            names.add(path)
            dest = directory.joinpath(*path.parts)
            if entry.is_dir():
                dest.mkdir(parents=True, exist_ok=True)
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                with source.open(entry) as src, dest.open('xb') as out:
                    shutil.copyfileobj(src, out)
    if not inventory(directory):
        raise ValueError('empty artifact archive')


def verify_bundle(directory, expected):
    report = json.loads((directory / 'bundle.json').read_text(encoding='utf-8'))
    if (report['schema_version'] != 1 or report['identity'] != expected
            or report['status'] not in ('passed', 'incomplete')
            or report['native_l4'] != 0 or report['ready_for_full_rust'] is not False):
        raise ValueError('combined artifact context mismatch')
    files = inventory(directory)
    if not {'bundle.json', 'README.md'} <= files.keys():
        raise ValueError('combined artifact metadata missing')
    evidence = {k: v for k, v in files.items() if k not in ('bundle.json', 'README.md')}
    if (report['files'] != evidence or any(PurePosixPath(k).parts[0] not in INVENTORY_FOLDERS for k in evidence)):
        raise ValueError('combined artifact file inventory or SHA-256 mismatch')
    return report


class GitHubArtifacts:
    def __init__(self):
        self.repo = os.environ['GITHUB_REPOSITORY']
        self.run = os.environ['GITHUB_RUN_ID']
        if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', self.repo) or not self.run.isdecimal():
            raise ValueError('invalid GitHub repository/run context')

    def list(self):
        rows = []
        for page in range(1, 1001):
            endpoint = f'repos/{self.repo}/actions/runs/{self.run}/artifacts?per_page=100&page={page}'
            data = subprocess.run(['gh', 'api', endpoint], check=True, capture_output=True, timeout=120)
            items = json.loads(data.stdout)['artifacts']
            rows.extend(items)
            if len(items) < 100:
                break
        else:
            raise ValueError('artifact pagination did not terminate')
        if len({a['id'] for a in rows}) != len(rows):
            raise ValueError('duplicate artifact IDs in listing')
        return rows

    def download(self, artifact_id, path):
        retry_read(lambda: gh_download(self.repo, artifact_id, path),
                   f'Artifact {artifact_id} ZIP download')

    def delete(self, artifact_id):
        subprocess.run(['gh', 'api', '--method', 'DELETE',
                        f'repos/{self.repo}/actions/artifacts/{artifact_id}'], check=True, timeout=120)


def fetch(api, artifact, path):
    api.download(artifact['id'], path)
    declared = artifact.get('digest')
    if declared and declared != 'sha256:' + hosted.digest(path):
        raise ValueError('artifact download digest mismatch: ' + artifact['name'])


def receipt_dirs(directory, current):
    for folder in FOLDERS:
        parent = directory / folder
        if not parent.exists():
            continue
        for path in sorted(parent.iterdir()):
            kind = classify(path.name, current)
            if not path.is_dir() or kind is None or kind[0] != folder or not inventory(path):
                raise ValueError('unexpected or empty receipt directory: ' + str(path))
            yield folder, path


def overlay(bundle, folder, path):
    dest = bundle / folder / path.name
    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(path, dest)


def prepare(api, bundle, journal, current):
    bundle.mkdir(parents=True, exist_ok=False)
    selected = []
    for artifact in api.list():
        kind = classify(artifact['name'], current)
        if kind is None or artifact.get('expired'):
            continue
        folder, attempt = kind
        if folder == 'previous' and attempt == current['attempt']:
            raise ValueError('current attempt already has a combined artifact')
        workflow_run = artifact.get('workflow_run') or {}
        if (workflow_run.get('head_sha', current['commit']) != current['commit']
                or str(workflow_run.get('id', current['run_id'])) != current['run_id']):
            raise ValueError('artifact run/commit mismatch')
        selected.append((folder, attempt, artifact))
    if len({x[2]['name'] for x in selected}) != len(selected):
        raise ValueError('ambiguous artifact names')
    entries = []
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        # Recover successful receipts from earlier combined ZIPs, oldest first.
        # Preserve the original prior ZIP verbatim, including earlier failures.
        for folder, attempt, artifact in sorted(selected, key=lambda x: (x[0] != 'previous', x[1], x[2]['name'])):
            name = artifact['name']
            archive = work / f"{artifact['id']}.zip"
            fetch(api, artifact, archive)
            extracted = work / f"{artifact['id']}-files"
            extract_checked(archive, extracted)
            if folder == 'previous':
                verify_bundle(extracted, {**current, 'attempt': attempt})
                for receipt_folder, path in receipt_dirs(extracted, {**current, 'attempt': attempt}):
                    overlay(bundle, receipt_folder, path)
                dest = bundle / 'history' / (name + '.zip')
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(archive, dest)
                evidence = {'path': dest.relative_to(bundle).as_posix(), 'sha256': hosted.digest(dest)}
            else:
                dest = bundle / folder / name
                if dest.exists():
                    shutil.rmtree(dest)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copytree(extracted, dest)
                evidence = {'path': dest.relative_to(bundle).as_posix(), 'files': inventory(extracted)}
            entries.append({'id': artifact['id'], 'name': name, **evidence})
            print('Collected ' + name, flush=True)
    hosted.write(journal, {'identity': current, 'sources': entries})
    return entries


def missing_receipts(bundle, current):
    names = {path.name for _, path in receipt_dirs(bundle, current)}
    missing = sorted({f"AxiomInfer-pre-rust-{current['run_id']}-{s}" for s in hosted.SUITES} - names)
    for folder in ('provider-receipts', 'regression-receipts'):
        if not any(classify(name, current)[0] == folder for name in names):
            missing.append(folder)
    return missing


def cleanup(api, bundle, journal, current, combined_id):
    # Never delete on an incomplete/corrupt transfer. A red *test* may still
    # have a completely collected, hash-verified artifact.
    verify_bundle(bundle, current)
    record = json.loads(journal.read_text(encoding='utf-8'))
    if record['identity'] != current:
        raise ValueError('cleanup journal belongs to another run or attempt')
    rows = {a['id']: a for a in api.list()}
    artifact = rows.get(combined_id)
    if not artifact or artifact['name'] != combined_name(current) or artifact.get('expired'):
        raise ValueError('uploaded combined artifact ID not found in this run')
    with tempfile.TemporaryDirectory() as work:
        archive = Path(work) / 'combined.zip'
        fetch(api, artifact, archive)
        downloaded = Path(work) / 'downloaded'
        extract_checked(archive, downloaded)
        verify_bundle(downloaded, current)
        if inventory(downloaded) != inventory(bundle):
            raise ValueError('uploaded combined archive differs from local bundle')
    missing = missing_receipts(bundle, current)
    if missing:
        print('::warning::Incomplete artifact collection; preserving intermediates: ' + ', '.join(missing), flush=True)
        return []
    # Validate *all* deletion candidates before making the first API call.
    candidates = []
    seen = set()
    for entry in record['sources']:
        aid, name = entry['id'], entry['name']
        kind = classify(name, current)
        if aid in seen or aid == combined_id or kind is None or name == combined_name(current):
            raise ValueError('unexpected cleanup candidate')
        seen.add(aid)
        folder, _ = kind
        expected_path = ('history/' + name + '.zip') if folder == 'previous' else f'{folder}/{name}'
        if entry['path'] != expected_path:
            raise ValueError('cleanup journal path mismatch')
        source = bundle / expected_path
        if folder == 'previous':
            if hosted.digest(source) != entry['sha256']:
                raise ValueError('previous archive changed before cleanup')
        elif inventory(source) != entry['files'] or not entry['files']:
            raise ValueError('receipt changed before cleanup')
        if aid in rows:
            if rows[aid]['name'] != name:
                raise ValueError('cleanup artifact identity changed')
            candidates.append(aid)
    for aid in candidates:
        api.delete(aid)
        print(f'Retired source artifact {aid}; verified combined ZIP retained', flush=True)
    return candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=('prepare', 'cleanup'))
    parser.add_argument('--bundle', type=Path, required=True)
    parser.add_argument('--journal', type=Path, required=True)
    parser.add_argument('--combined-id', type=int)
    args = parser.parse_args()
    current = hosted.identity()
    api = GitHubArtifacts()
    if current['run_id'] != api.run:
        raise ValueError('audit context and GitHub API run mismatch')
    if args.command == 'prepare':
        prepare(api, args.bundle, args.journal, current)
    else:
        if args.combined_id is None:
            parser.error('cleanup requires the successful upload artifact ID')
        cleanup(api, args.bundle, args.journal, current, args.combined_id)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

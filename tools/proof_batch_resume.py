#!/usr/bin/env python3
"""Versioned cumulative proof progress and a validated ``current`` retry pointer.

This orchestrates the existing proof kernel runner without changing its context
hash or plan schema. A retry descriptor names the *full* bank and a pinned
ledger, so dependency closure and evidence for unselected targets are retained.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tempfile
from zipfile import ZipFile

from tools import proof_bank as bank
from tools import proof_batch as pb
from tools import collect_proof_batch as collector

ROOT = pb.ROOT
LEGACY = pb.DEFAULT_PROGRESS
MASTER = bank.MASTER.as_posix()
CURRENT = bank.CURRENT
KIND = 'axiominfer-retry'


def repo_file(root, name):
    p = pb.inside(root, name)
    if not p.is_relative_to((root / bank.DIRECTORY).resolve()):
        raise ValueError('retry file outside proof bank directory')
    return p


def pointer(root):
    name = (root / CURRENT).read_text(encoding='utf-8').strip()
    repo_file(root, name)
    return name


def state_from_descriptor(root, descriptor):
    name = descriptor['state_path']
    if pb.digest(repo_file(root, name)) != descriptor['state_sha256']:
        raise ValueError('retry progress digest mismatch')
    return name


def previous_state(root=ROOT):
    """Use the pinned state even if the full bank has since been edited."""
    current = pb.read(repo_file(root, pointer(root)))
    if current.get('kind') == KIND:
        return state_from_descriptor(root, current)
    return LEGACY  # Round 53 compatibility during the one-time migration.


def descriptor(manifest, state, root=ROOT):
    plan = pb.make_plan(manifest, state, root=root)
    prior, selected = set(plan['prior']), set(plan['selected'])
    return {'schema_version': 1, 'kind': KIND, 'manifest': manifest,
            'state_path': state, 'state_sha256': pb.digest(repo_file(root, state)),
            'context_sha256': plan['context'],
            'bank_sha256': pb.sha(pb.canonical({'manifest': pb.digest(repo_file(root, manifest)),
                                               'problems': plan['problems']})),
            'original_total': len(plan['problems']), 'previously_proved': len(prior),
            'unresolved_targets': plan['wanted'],
            'replay_prerequisites': [p for p in plan['selected'] if p in prior],
            'skipped': plan['skipped'],
            'selected': plan['selected'], 'scheduled': len(selected)}


def resolve(manifest='current', progress='', root=ROOT):
    path = pointer(root) if manifest == 'current' else manifest
    data = pb.read(repo_file(root, path))
    if data.get('kind') == KIND:
        if progress:
            raise ValueError('current retry already pins its progress; generate a new retry to change it')
        state = state_from_descriptor(root, data)
        expected = descriptor(data['manifest'], state, root)
        if data != expected:
            raise ValueError('retry manifest is stale; run proof_batch_resume prepare and commit the new pointer')
        return data['manifest'], state
    if progress:
        repo_file(root, progress)
    return path, progress or previous_state(root)


def make_plan(manifest='current', progress='', only='', shards=16, force=False, root=ROOT):
    full, state = resolve(manifest, progress, root)
    return pb.make_plan(full, state, only, shards, force, root)


def valid_records(manifest, records, root=ROOT):
    _, problems, order = pb.load_bank(manifest, root)
    ctx, _ = pb.context(root)
    known = {}
    for pid in order:
        if (pid in records and pb.proof_matches(problems[pid], records[pid], ctx)
                and all(d in known for d in problems[pid]['depends_on'])):
            known[pid] = records[pid]
    return known


def unpack(archive, directory):
    """Read only regular, bounded, uniquely named members of trusted run ZIPs."""
    with ZipFile(archive) as z:
        seen = set()
        total = 0
        for info in z.infolist():
            name = PurePosixPath(info.filename)
            if (name.is_absolute() or '..' in name.parts or '\\' in info.filename
                    or not name.parts or str(name) in seen
                    or stat.S_ISLNK(info.external_attr >> 16)):
                raise ValueError('unsafe or duplicate evidence member: ' + info.filename)
            seen.add(str(name))
            total += info.file_size
            if total > 2 * 1024**3 or info.file_size > 256 * 1024**2:
                raise ValueError('evidence ZIP exceeds import size limit')
            dest = directory.joinpath(*name.parts)
            if info.is_dir():
                dest.mkdir(parents=True, exist_ok=True)
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                with z.open(info) as source, dest.open('xb') as target:
                    shutil.copyfileobj(source, target)


def import_evidence(archive, root=ROOT):
    """Replay archived collection against the exact historical Git checkout.

    Never trust a downloaded next-progress.json alone. No Lean compilation or
    historical scripts are executed. This is a provenance/audit replay, not a
    fresh kernel check; the supplied Actions evidence is a trusted input.
    """
    with tempfile.TemporaryDirectory(prefix='infer-resume-') as tmp:
        temp = Path(tmp)
        evidence, checkout = temp/'evidence', temp/'checkout'
        unpack(archive, evidence)
        plan = pb.read(evidence/'plan.json')
        commit = plan['commit']
        if not re.fullmatch(r'[0-9a-f]{40}', commit):
            raise ValueError('invalid archived commit')
        subprocess.run(['git', 'worktree', 'add', '--quiet', '--detach', str(checkout), commit],
                       cwd=root, check=True)
        try:
            receipt = collector.collect_evidence(plan, evidence/'shards', temp/'replay', checkout)
            if receipt['collection_status'] not in ('complete', 'partial'):
                raise ValueError('invalid archived collection: ' + receipt['collection_status'])
            replay = temp/'replay'
            for name in ('combined-summary.json', 'next-progress.json', 'next-selection.json'):
                if pb.read(evidence/name) != pb.read(replay/name):
                    raise ValueError('archived collection mismatch: ' + name)
            records = pb.read(replay/'next-progress.json')['proved']
            report = {'archive': Path(archive).name, 'archive_sha256': pb.digest(Path(archive)),
                      'commit': commit, 'plan_id': plan['plan_id'],
                      'collection_status': receipt['collection_status'],
                      'counts': receipt['counts'], 'accepted_records': len(records)}
            # Keep previous valid records if a replay was interrupted. New
            # successes are accepted only after collection replay above.
            return {**plan['prior'], **records}, report
        finally:
            subprocess.run(['git', 'worktree', 'remove', '--force', str(checkout)], cwd=root, check=True)


def prepare(manifest=MASTER, previous=None, evidence=(), state=None, output=None,
            set_current=True, root=ROOT):
    """Create immutable numbered snapshots; never overwrite existing history."""
    previous = previous or previous_state(root)
    old = pb.read(repo_file(root, previous))
    if old.get('schema_version') != 1 or not isinstance(old.get('proved'), dict):
        raise ValueError('invalid previous ledger')
    records = dict(old['proved'])
    reports = []
    _, problems, _ = pb.load_bank(manifest, root)
    ctx, _ = pb.context(root)
    for archive in evidence:
        accepted, report = import_evidence(archive, root)
        # Never let an older, now-incompatible result overwrite current valid
        # evidence. Dependency closure is enforced on the merged records below.
        matching = {pid: rec for pid, rec in accepted.items()
                    if pid in problems and pb.proof_matches(problems[pid], rec, ctx)}
        records.update(matching)
        report['matching_current_context'] = len(matching)
        reports.append(report)
    known = valid_records(manifest, records, root)
    directory = root / bank.DIRECTORY
    versions = [int(m.group(1)) for p in directory.glob('l4-bank-next-*.json')
                if (m := re.fullmatch(r'l4-bank-next-(\d+)\.json', p.name))]
    version = max(versions, default=0) + 1
    state = state or (bank.DIRECTORY / f'l4-bank-progress-{version:02d}.json').as_posix()
    output = output or (bank.DIRECTORY / f'l4-bank-next-{version:02d}.json').as_posix()
    history = (bank.DIRECTORY / f'l4-bank-attempt-history-{version:02d}.json').as_posix()
    targets = [root/state, root/output, root/history]
    if (len(set(p.resolve() for p in targets)) != 3 or
            any(not p.resolve().is_relative_to(directory.resolve()) or p.exists() for p in targets)):
        raise ValueError('retry outputs must be new distinct files in the proof bank directory')
    try:
        pb.write(root/state, {'schema_version': 1, 'proved': known})
        next_retry = descriptor(manifest, state, root)
        pb.write(root/output, next_retry)
        pb.write(root/history, {'schema_version': 1, 'previous_state': previous,
                               'state_path': state, 'retry_path': output,
                               'evidence': reports, 'retained': len(known),
                               'invalidated': sorted(set(records)-set(known)),
                               'selection': {k: next_retry[k] for k in ('unresolved_targets', 'replay_prerequisites', 'skipped')}})
    except BaseException:
        for p in targets:
            p.unlink(missing_ok=True)
        raise
    if set_current:
        current = root / CURRENT
        temporary = current.with_suffix('.tmp')
        temporary.write_text(output + '\n', encoding='utf-8')
        temporary.replace(current)
    return next_retry


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('plan')
    p.add_argument('--manifest', default='current'); p.add_argument('--progress', default='')
    p.add_argument('--only', default=''); p.add_argument('--shards', type=int, default=16)
    p.add_argument('--force', action='store_true'); p.add_argument('--out', type=Path, required=True)
    p = sub.add_parser('prepare')
    p.add_argument('--manifest', default=MASTER); p.add_argument('--previous')
    p.add_argument('--evidence', action='append', type=Path, default=[])
    p.add_argument('--state'); p.add_argument('--output'); p.add_argument('--no-set-current', action='store_true')
    a = parser.parse_args(argv)
    if a.command == 'prepare':
        result = prepare(a.manifest, a.previous, a.evidence, a.state, a.output, not a.no_set_current)
        print(json.dumps({k: result[k] for k in ('state_path', 'original_total', 'previously_proved', 'scheduled')}, indent=2))
    else:
        plan = make_plan(a.manifest, a.progress, a.only, a.shards, a.force)
        pb.write(a.out, plan)
        print(json.dumps({'plan_id': plan['plan_id'], 'selected': len(plan['selected']),
                          'skipped': len(plan['skipped']), 'shards': len(plan['shards'])}))


if __name__ == '__main__':
    main()

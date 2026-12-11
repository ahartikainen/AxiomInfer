#!/usr/bin/env python3
"""Collect proof evidence independently of the success of the proofs.

Keep this orchestration separate from proof_batch.py so that existing audited
proof records retain their exact verification context. The strict local
``proof_batch.py collect`` command remains available as a proof-completeness
check. Actions uses this evidence-collection entry point instead.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from tools import proof_batch as pb


def collect_evidence(plan, artifacts, out, root=pb.ROOT):
    combined = pb.collect(plan, artifacts, out, root)
    expected = [s['id'] for s in plan['shards']]
    collected, missing, unusable, invalid = [], [], [], []
    for shard in plan['shards']:
        idx = shard['id']
        directory = artifacts / f'shard-{idx}'
        if not directory.is_dir() or not any(p.is_file() for p in directory.rglob('*')):
            missing.append(idx)
            continue
        collected.append(idx)
        statuses = {combined['results'][pid]['status'] for pid in shard['problems']}
        if 'missing_or_invalid_shard' in statuses:
            unusable.append(idx)
            # A setup failure may leave only logs or a partial report. Keep
            # those diagnostics. Reject mismatched reports with full metadata.
            if (directory/'summary.json').is_file() and (directory/'toolchain.json').is_file():
                invalid.append(idx)
        if 'invalid_evidence' in statuses and idx not in invalid:
            invalid.append(idx)
    if invalid:
        status = 'invalid_evidence'
    elif expected and not collected:
        status = 'no_evidence'
    elif missing or unusable:
        status = 'partial'
    else:
        status = 'complete'
    receipt = {'schema_version': 1, 'plan_id': plan['plan_id'], 'commit': plan['commit'],
               'collection_status': status, 'proof_batch_status': combined['status'],
               'expected_shards': expected, 'collected_shards': collected,
               'missing_shards': missing, 'unusable_shards': unusable,
               'invalid_shards': invalid, 'all_shards_collected': not missing,
               'counts': combined['counts'], 'retained_proved': combined['retained_proved'],
               'next_unresolved': combined['next_unresolved']}
    pb.write(out/'collection.json', receipt)
    return receipt


def main(argv=None, *, root=pb.ROOT):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args(argv)
    receipt = collect_evidence(pb.read(args.plan), args.artifacts, args.out, root)
    print(json.dumps(receipt, indent=2), flush=True)
    # Unsolved/blocked/timed-out proofs are research results, not collector
    # failures. Actual missing-all or invalid evidence still fails visibly.
    return 0 if receipt['collection_status'] in ('complete', 'partial') else 1


if __name__ == '__main__':
    raise SystemExit(main())

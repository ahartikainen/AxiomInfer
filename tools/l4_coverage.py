#!/usr/bin/env python3
"""Fail-closed inventory of the L4 programme, not an automatic promotion tool."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from pathlib import Path

from . import proof_batch as pb
from . import proof_bank

ROOT = pb.ROOT
REGISTRY = Path('verification/l4-coverage.json')
REQUIRED_GATES = {
    'reference-completeness', 'numerical-completeness', 'native-source-ir',
    'native-refinement', 'transitive-dependencies', 'build-attestation',
}
GROUP_ALIASES = {'rmhmc-model-integration': 'rmhmc'}


def unique(rows, key='id'):
    found = {}
    for row in rows:
        name = row[key]
        if name in found:
            raise ValueError(f'duplicate coverage ID: {name}')
        found[name] = row
    return found


def inspect(root=ROOT):
    registry = pb.read(root / REGISTRY)
    levels = pb.read(root / 'verification/levels.json')
    obligations = pb.read(root / 'verification/obligations.json')
    proofs = unique(pb.read(root / 'verification/proofs.json')['theorems'], 'theorem')
    bank, problems, _ = proof_bank.check(root)
    actual = unique(levels['components'])
    catalog = unique(registry['components'])
    actual_obligations = unique(obligations['obligations'])
    catalog_obligations = unique(registry['obligations'])
    groups = registry['groups']
    if registry.get('schema_version') != 1 or set(registry['gates']) != REQUIRED_GATES:
        raise ValueError('L4 gate schema mismatch')
    if set(actual) != set(catalog) or set(actual_obligations) != set(catalog_obligations):
        raise ValueError('L4 registry must cover every current component and obligation exactly once')
    candidates = defaultdict(list)
    for p in bank['problems']:
        g = GROUP_ALIASES.get(p['group'], p['group'])
        if g not in groups:
            raise ValueError(f'uncatalogued bank group: {g}')
        candidates[g].append(p['id'])
    for g, details in groups.items():
        if not all(details.get(k) for k in ('reference', 'numeric', 'native')):
            raise ValueError(f'incomplete group requirements: {g}')
        if not set(details['initial_candidate_ids']).issubset(candidates[g]):
            raise ValueError(f'stale initial bank mapping: {g}')
    for name, row in catalog.items():
        original = actual[name]
        if row['baseline_level'] != original['level']:
            raise ValueError(f'baseline maturity changed: {name}')
        if set(row['required_gates']) != REQUIRED_GATES or set(row['gate_status']) != REQUIRED_GATES:
            raise ValueError(f'missing required L4 gate: {name}')
        if row['group'] not in groups or not candidates[row['group']]:
            raise ValueError(f'no reference bank group for: {name}')
        sources = {proofs[t]['source'] for t in original['required_theorems']}
        if set(row['reference_sources']) != sources or any(not (root / s).is_file() for s in sources):
            raise ValueError(f'baseline proof source inventory changed: {name}')
        # There is no native verifier in the current repository. Refuse all
        # promotion rather than accepting a manually edited gate status.
        if row['native_evidence'] is not None or any(s != 'open' for s in row['gate_status'].values()):
            raise ValueError(f'native evidence verification is not implemented: {name}')
    for name, row in catalog_obligations.items():
        original = actual_obligations[name]
        if row['group'] not in groups or row['baseline_status'] != original['status'] or row['goal'] != original['goal']:
            raise ValueError(f'obligation registry changed: {name}')
        if row['depends'] != original.get('depends', []) or row['work_status'] != 'open-for-l4':
            raise ValueError(f'obligation dependency or work-status mismatch: {name}')
    if levels['native_l4'] or any(c['level'] == 'L4' for c in actual.values()):
        raise ValueError('native L4 promotion requires a real native proof verifier')
    # Scope count refers to the current registry, not unknown future native operations.
    return {'status': 'planning-only', 'scope_count': len(actual),
            'baseline_levels': dict(Counter(c['level'] for c in actual.values())),
            'obligation_count': len(actual_obligations),
            'native_l4_count': 0, 'open_gate_count': len(actual) * len(REQUIRED_GATES),
            'bank_count': len(problems), 'groups': {g: {'scope_count': sum(r['group'] == g for r in catalog.values()),
                'obligation_count': sum(r['group'] == g for r in catalog_obligations.values()),
                'candidate_ids': candidates[g]} for g in groups},
            'native_blocker': 'No actual Rust/IR implementation and checked native correspondence in this checkout.',
            'reference_gaps': [n for n, c in actual.items() if c['level'] == 'L0']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--require-l4', action='store_true', help='Fail until actual native verification is implemented and all required gates pass.')
    args = parser.parse_args()
    result = inspect()
    if args.out:
        pb.write(args.out, result)
    print(f"L4 plan: {result['scope_count']} scopes, {result['obligation_count']} obligations, "
          f"{result['open_gate_count']} open scope gates, {result['bank_count']} candidate targets; native L4 = 0")
    return 1 if args.require_l4 else 0


if __name__ == '__main__':
    raise SystemExit(main())

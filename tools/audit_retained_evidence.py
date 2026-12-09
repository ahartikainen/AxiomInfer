#!/usr/bin/env python3
"""Consolidate source-bound theorem logs from incremental validation archives.

This checks provenance consistency and coverage, not Lean's kernel again.
The archived reports/logs are trusted inputs, not signed attestations.
For a fresh kernel audit use tools/audit_proofs.py instead.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$", re.M)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def consolidate(archives: list[Path], root: Path = ROOT) -> dict:
    current = {row['theorem']: row for row in json.loads((root / 'verification/proofs.json').read_text())['theorems']}
    coverage = {}
    bundles = []
    current_sources = {p.relative_to(root).as_posix(): digest(p.read_bytes()) for p in (root / 'AxiomInfer').rglob('*.lean')}
    for row in current.values():
        require(current_sources.get(row['source']) == row['source_sha256'], f"Current registry mismatch: {row['source']}")
    for path in archives:
        label = path.name.removeprefix('axiominfer-').removesuffix('-validation.zip')
        with ZipFile(path) as z:
            report = json.loads(z.read(label + '-final-validation.json'))
            require(report['status'].startswith('passed'), f'{path}: report is not successful')
            inputs = report.get('input_sha256', report.get('files_sha256', {}))
            sources = report.get('source_hashes', {k: v for k, v in inputs.items() if k.startswith('AxiomInfer/') and k.endswith('.lean')})
            require(bool(sources), f'{path}: missing source inventory')
            for k, v in sources.items():
                require(current_sources.get(k) == v, f'{path}: changed dependency source {k}')
            for name in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean'):
                require(inputs.get(name) == digest((root / name).read_bytes()), f'{path}: changed dependency lock {name}')
            registry_bytes = z.read('verification/proofs.json')
            require(inputs.get('verification/proofs.json') == digest(registry_bytes), f'{path}: registry digest mismatch')
            old = {r['theorem']: r for r in json.loads(registry_bytes)['theorems']}
            # Older reports hash either the audit script or the structured
            # result instead of the log. Reconcile those schemas explicitly.
            expected = ([r['audit_sha256'] for r in report['rounds']] if 'rounds' in report else [report['audit_sha256']])
            members = {digest(z.read(n)): n for n in z.namelist() if not n.endswith('/')}
            count = 0
            for sha in expected:
                require(sha in members, f'{path}: missing recorded audit artifact {sha}')
                artifact = members[sha]
                evidence = None
                if artifact.endswith('.log'):
                    log_name = artifact
                elif artifact.endswith('.lean') and label == 'round10':
                    # Round 10 recorded the input script hash and a separate
                    # successful execution log and exit code.
                    log_name = 'round10-audit.log'
                    require(z.read('round10-audit.exit').strip() == b'0', f'{path}: unsuccessful audit exit')
                    evidence = {r['theorem']: sorted(r['axioms']) for r in report['theorems']}
                    requested = set(re.findall(r'^#print axioms (\S+)', z.read(artifact).decode('utf-8'), re.M))
                    require(requested == set(evidence), f'{path}: script/report theorem mismatch')
                elif artifact.endswith('.json'):
                    # Round 15-21 recorded the structured audit result hash.
                    log_name = artifact.removesuffix('.json') + '.log'
                    result = json.loads(z.read(artifact))
                    require(result['status'] == 'passed' and result['returncode'] == 0 and result['source_unchanged'], f'{path}: unsuccessful structured audit')
                    require(all(r['passed'] and sources.get(r['source']) == r['sha256'] for r in result['theorems']), f'{path}: failed or changed structured theorem')
                    evidence = {r['theorem']: sorted(r['axioms']) for r in result['theorems']}
                else:
                    raise ValueError(f'{path}: unsupported audit artifact {artifact}')
                log_bytes = z.read(log_name)
                log = log_bytes.decode('utf-8')
                require(not re.search(r': error:', log), f'{path}: audit log contains errors')
                parsed = {name: sorted(x.strip() for x in ax.split(',') if x.strip()) for name, ax in AXIOM_LINE.findall(log)}
                if evidence is not None:
                    require(parsed == evidence, f'{path}: audit log/structured evidence mismatch')
                for name, ax in AXIOM_LINE.findall(log):
                    axioms = sorted(x.strip() for x in ax.split(',') if x.strip())
                    require(set(axioms) <= ALLOW, f'{path}: unexpected axiom in {name}')
                    require(name in old and name in current, f'{path}: unknown theorem {name}')
                    a, b = old[name], current[name]
                    require(a['source'] == b['source'] and a['source_sha256'] == b['source_sha256'], f'{path}: changed theorem source {name}')
                    require(sources.get(a['source']) == a['source_sha256'], f'{path}: source not bound to report {name}')
                    require(name not in coverage, f'{path}: duplicate evidence for {name}')
                    coverage[name] = {'archive': path.name, 'log': log_name, 'log_sha256': digest(log_bytes), 'recorded_artifact': artifact, 'recorded_sha256': sha, 'source': a['source'], 'source_sha256': a['source_sha256'], 'axioms': axioms}
                    count += 1
            bundles.append({'archive': path.name, 'theorems': count, 'source_files': len(sources)})
    missing = sorted(current.keys() - coverage.keys())
    require(not missing, f'Missing theorem evidence: {missing}')
    return {'status': 'complete_retained_evidence_coverage', 'fresh_kernel_audit': False, 'theorems': len(coverage), 'archives': bundles, 'coverage': coverage}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archives', type=Path, nargs='+')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = consolidate(args.archives)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'coverage'}, indent=2))


if __name__ == '__main__':
    main()

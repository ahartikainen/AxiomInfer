#!/usr/bin/env python3
"""Retain the complete Round 61 joint audit without upgrading L4 claims.

This validates consistency of supplied Actions evidence against local sources;
not a cryptographic attestation by GitHub or a substitute for a fresh build.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import zipfile

from . import integrate_proofs as ip
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope

ARCHIVE = Path('verification/evidence/round61-integrated-audit.zip')
RECEIPT = Path('verification/integrated-audit-receipt.json')
REMOTE_COMMIT = '1b21daf6c2218e8397fabf7dcd2053bf764556dd'
RUN_ID = 48717250181
RUN_ATTEMPT = 1
PREFIX = 'local/integrated/'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def successful(result):
    return (isinstance(result, dict) and type(result.get('returncode')) is int
            and result['returncode'] == 0 and result.get('timeout') is False)


@validation_scope
def validate_archive(archive, root=pb.ROOT):
    registry = ip.check(root)
    rows = {r['id']: r for r in registry['modules']}
    names = [name for row in registry['modules'] for name in row['theorems']]
    expected_axioms = {k: v for row in registry['modules'] for k, v in row['axioms'].items()}
    required = {'integrated-proofs.json', *(PREFIX + p for p in (
        'integration.json', 'toolchain.json', 'core-build.json', 'core-build.log',
        'Audit.lean', 'axioms.log', 'logs/umbrella.log')),
        *(PREFIX + 'logs/' + pid + '.log' for pid in rows)}
    with zipfile.ZipFile(archive) as z:
        entries = z.infolist()
        require(len(entries) == len(required) and set(z.namelist()) == required,
                'archive inventory differs or contains duplicates')
        require(sum(x.file_size for x in entries) <= 16 * 1024**2, 'oversized audit archive')
        require(z.testzip() is None, 'corrupt audit archive')
        def read(name):
            return json.loads(z.read(PREFIX + name))
        archived_registry = z.read('integrated-proofs.json')
        require(archived_registry == (root / ip.REGISTRY).read_bytes(), 'registry bytes differ')
        report = read('integration.json')
        require(report.get('schema_version') == 1 and report.get('status') == 'joint_kernel_checked'
                and report.get('full') is True and report.get('native_l4') == [], 'not a complete joint audit')
        require(report.get('commit') == REMOTE_COMMIT, 'remote commit mismatch')
        require(report.get('source_context') == registry['source_context'] == pb.context(root)[0],
                'proof context mismatch')
        require(report.get('registry_sha256') == pb.sha(archived_registry), 'registry digest mismatch')
        lock = pb.read(root / 'lake-manifest.json')
        expected_toolchain = {'lean_revision': pb.LEAN_REV,
                              'packages': {p['name']: p['rev'] for p in lock['packages']}}
        require(read('toolchain.json') == expected_toolchain, 'toolchain mismatch')
        core = read('core-build.json')
        core_imports = sorted({m for row in rows.values() for m in row['core_imports']})
        require(successful(core) and core.get('argv') == ['lake', 'build',
                *('+' + m + ':olean' for m in core_imports)], 'core build incomplete')
        require(set(report.get('modules', {})) == set(rows), 'module results incomplete')
        for pid, row in rows.items():
            result = report['modules'][pid]
            require(successful(result), f'module did not pass: {pid}')
            require(result.get('source_sha256') == row['integrated_sha256'] == pb.digest(root / row['path']),
                    f'module source mismatch: {pid}')
            require(result.get('log_sha256') == pb.sha(z.read(PREFIX + 'logs/' + pid + '.log')),
                    f'module log mismatch: {pid}')
            require('-DwarningAsError=true' in result.get('argv', []), f'warnings not fatal: {pid}')
        umbrella, audit = report.get('umbrella'), report.get('audit')
        require(successful(umbrella) and successful(audit), 'umbrella or axiom audit failed')
        require(all('-DwarningAsError=true' in r.get('argv', []) for r in (umbrella, audit)),
                'warnings not fatal in joint audit')
        require(pb.digest(root / 'AxIProofs.lean') == registry['umbrella_sha256'], 'umbrella source mismatch')
        expected_source = ('import AxIProofs\n\n' + '\n'.join('#print axioms ' + n for n in names) + '\n').encode()
        require(z.read(PREFIX + 'Audit.lean') == expected_source, 'joint audit source differs')
        log = z.read(PREFIX + 'axioms.log')
        require(audit.get('log_sha256') == pb.sha(log), 'axiom log digest mismatch')
        require(pb.parse_audit(log.decode('utf-8'), names) == audit.get('axioms') == expected_axioms,
                'joint axioms differ from approved evidence')
        return {'schema_version': 1, 'status': 'joint_kernel_checked',
                'evidence_origin': 'user_supplied_github_actions_artifact',
                'remote_commit': REMOTE_COMMIT, 'run_id': RUN_ID, 'run_attempt': RUN_ATTEMPT,
                'archive': ARCHIVE.as_posix(), 'archive_sha256': pb.digest(Path(archive)),
                'source_context': registry['source_context'], 'registry_sha256': pb.sha(archived_registry),
                'umbrella_sha256': registry['umbrella_sha256'], 'axiom_log_sha256': pb.sha(log),
                'module_count': len(rows), 'theorem_count': len(names), 'core_targets': len(core_imports),
                'toolchain': expected_toolchain, 'native_l4': []}


@cached_check
def check(root=pb.ROOT):
    receipt = validate_archive(root / ARCHIVE, root)
    require(receipt == pb.read(root / RECEIPT), 'integration receipt differs')
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retain', action='store_true', help='record verified supplied archive')
    args = parser.parse_args()
    if args.retain:
        receipt = validate_archive(pb.ROOT / ARCHIVE)
        pb.write(pb.ROOT / RECEIPT, receipt)
    else:
        receipt = check()
    print(receipt['status'], receipt['module_count'], 'modules;', receipt['theorem_count'], 'theorems')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

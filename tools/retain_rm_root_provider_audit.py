#!/usr/bin/env python3
"""Validate the Round 65 Actions evidence against pinned reference sources.

This is source/evidence consistency checking, not a fresh kernel run or signed
attestation. Historical Lean import names and proof context remain unchanged.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import tempfile
import zipfile

from . import audit_rm_root_provider as audit
from . import audit_rm_provider as rp
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import retain_rm_provider_audit as previous
from .retain_integrated_audit import require, successful

ARCHIVE = Path('verification/evidence/round65-rm-root-provider-audit.zip')
RECEIPT = Path('verification/rm-root-provider-audit-receipt.json')
COMMIT = '461d0b85fe3f70283a88bcd2d9cce33dc4ae7892'
RUN_ID = 48838517641
PREFIX = 'local/rm-root-provider/'


@validation_scope
def validate_archive(archive, root=pb.ROOT, expected_commit=COMMIT):
    registry = audit.check(root)
    prior = previous.check(root)
    required = {'rm-root-provider-contracts.json', 'rm-provider-audit-receipt.json'}
    required.update(PREFIX + p for p in ('rm-root-provider-audit.json', 'toolchain.json',
                    'core-build.log', 'Audit.lean', 'axioms.log', 'smoke.log'))
    required.update(PREFIX + 'logs/' + row['module'] + '.log' for row in registry['modules'])
    nested = PREFIX + 'rm-provider/'
    with zipfile.ZipFile(archive) as z:
        members = z.namelist()
        require(len(members) == len(set(members)), 'duplicate archive member')
        require(sum(x.file_size for x in z.infolist()) <= 16 * 1024**2, 'oversized root provider archive')
        require(z.testzip() is None, 'corrupt root provider archive')
        require({name for name in members if not name.startswith(nested)} == required,
                'root provider archive inventory differs')
        require(z.read('rm-root-provider-contracts.json') == (root/audit.REGISTRY).read_bytes(),
                'root provider registry differs')
        require(z.read('rm-provider-audit-receipt.json') == (root/previous.RECEIPT).read_bytes(),
                'retained RM provider receipt differs')
        def read(name):
            return json.loads(z.read(PREFIX + name))
        report = read('rm-root-provider-audit.json')
        require(report.get('schema_version') == 1 and report.get('status') ==
                'rm_root_provider_reference_kernel_checked' and report.get('native_l4') == []
                and report.get('commit') == expected_commit and report.get('source_context') == registry['source_context'],
                'incomplete or incompatible root provider audit')
        require(report.get('registry_sha256') == pb.digest(root/audit.REGISTRY), 'root registry digest differs')
        require(read('toolchain.json') == prior['toolchain'], 'root provider toolchain differs')
        require(successful(report.get('core_build')) and report['core_build'].get('argv') ==
                ['lake', 'build', *('+'+m+':olean' for m in registry['core_imports'])], 'root provider core build failed')
        require(set(report.get('modules', {})) == {r['module'] for r in registry['modules']},
                'root provider module inventory differs')
        def result_check(result, log, source_hash=None):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []),
                    'root provider result failed')
            if source_hash is not None:
                require(result.get('source_sha256') == source_hash, 'root provider source mismatch')
            require(result.get('log_sha256') == pb.sha(z.read(PREFIX+log)), 'root provider log mismatch')
        for row in registry['modules']:
            result_check(report['modules'][row['module']], 'logs/'+row['module']+'.log', row['sha256'])
        result_check(report.get('smoke'), 'smoke.log', registry['smoke']['sha256'])
        names = [name for row in registry['modules'] for name in row['theorems']]
        expected_source = ('import AxIRootProvider\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n').encode()
        require(z.read(PREFIX+'Audit.lean') == expected_source, 'root axiom source differs')
        result_check(report.get('audit'), 'axioms.log')
        axioms = pb.parse_audit(z.read(PREFIX+'axioms.log').decode('utf-8'), names)
        require(axioms == report['audit'].get('axioms'), 'root axiom report differs')
        require(report.get('rm_provider_report_sha256') == pb.sha(z.read(nested+'rm-provider-audit.json')),
                'nested RM provider report digest differs')
        # Reuse the earlier strict nested-report validator. The nested upload
        # does not repeat the prior registry/receipt files; use the local ones
        # already bound by audit.check and previous.check. The projected ZIP is
        # temporary validation input, not a new historical evidence archive.
        with tempfile.TemporaryDirectory() as td:
            projected = Path(td)/'nested.zip'
            with zipfile.ZipFile(projected, 'w') as dst:
                dst.writestr('rm-provider-contracts.json', (root/rp.REGISTRY).read_bytes())
                dst.writestr('provider-audit-receipt.json', (root/'verification/provider-audit-receipt.json').read_bytes())
                for name in members:
                    if name.startswith(nested):
                        dst.writestr(previous.PREFIX+name.removeprefix(nested), z.read(name))
            nested_receipt = previous.validate_archive(projected, root, expected_commit=expected_commit)
    return {'schema_version': 1, 'status': 'rm_root_provider_reference_kernel_checked',
            'native_l4': [], 'evidence_origin': 'user_supplied_github_actions_artifact',
            'remote_commit': expected_commit, 'run_id': RUN_ID, 'run_attempt': 1,
            'archive': ARCHIVE.as_posix(), 'archive_sha256': pb.digest(Path(archive)),
            'registry_sha256': pb.digest(root/audit.REGISTRY), 'source_context': registry['source_context'],
            'module_count': len(registry['modules']), 'theorem_count': len(names),
            'rm_provider_theorem_count': nested_receipt['theorem_count'],
            'base_provider_theorem_count': nested_receipt['base_provider_theorem_count'],
            'toolchain': prior['toolchain']}


@cached_check
def check(root=pb.ROOT):
    receipt = validate_archive(root/ARCHIVE, root)
    require(receipt == pb.read(root/RECEIPT), 'root provider receipt differs')
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retain', action='store_true')
    args = parser.parse_args()
    if args.retain:
        receipt = validate_archive(pb.ROOT/ARCHIVE)
        pb.write(pb.ROOT/RECEIPT, receipt)
    else:
        receipt = check()
    print(receipt['status'], receipt['theorem_count'], 'theorems')


if __name__ == '__main__':
    main()

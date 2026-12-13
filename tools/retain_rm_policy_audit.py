#!/usr/bin/env python3
"""Check historical Actions evidence against all bound source and dependency reports."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import tempfile
import zipfile

from . import audit_rm_policy as audit
from . import audit_rm_round_trip as trip_audit
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import retain_rm_round_trip_audit as previous
from .retain_integrated_audit import require, successful

ARCHIVE = Path('verification/evidence/round68-rm-policy-audit.zip')
RECEIPT = Path('verification/rm-policy-audit-receipt.json')
COMMIT = '8e8bbfb6c38dd6a7ec633f89dc2f1075b957bfed'
RUN_ID = 48944520872
PREFIX = 'local/rm-policy/'


@validation_scope
def validate_archive(archive, root=pb.ROOT, expected_commit=COMMIT):
    registry = audit.check(root)
    prior = previous.check(root)
    required = {'rm-policy-contracts.json', 'rm-round-trip-audit-receipt.json'}
    required.update(PREFIX + p for p in ('rm-policy-audit.json', 'toolchain.json', 'core-build.log', 'Audit.lean', 'axioms.log', 'smoke.log'))
    required.update(PREFIX + 'logs/' + row['module'] + '.log' for row in registry['modules'])
    nested = PREFIX + 'round-trip/'
    with zipfile.ZipFile(archive) as z:
        members = z.namelist()
        require(len(members) == len(set(members)), 'duplicate archive member')
        require(sum(x.file_size for x in z.infolist()) <= 64 * 1024**2, 'oversized round trip archive')
        require(z.testzip() is None, 'corrupt round trip archive')
        require({name for name in members if not name.startswith(nested)} == required,
                'RM policy archive inventory differs')
        require(z.read('rm-policy-contracts.json') == (root/audit.REGISTRY).read_bytes(),
                'RM policy registry differs')
        require(z.read('rm-round-trip-audit-receipt.json') == (root/previous.RECEIPT).read_bytes(),
                'retained round trip receipt differs')

        def read(name):
            return json.loads(z.read(PREFIX + name))

        report = read('rm-policy-audit.json')
        require(report.get('schema_version') == 1 and report.get('status') ==
                'rm_policy_reference_kernel_checked' and report.get('native_l4') == []
                and report.get('commit') == expected_commit and report.get('source_context') == registry['source_context'],
                'incomplete or incompatible round trip audit')
        require(report.get('registry_sha256') == pb.digest(root/audit.REGISTRY), 'RM policy registry digest differs')
        require(read('toolchain.json') == prior['toolchain'], 'RM policy toolchain differs')
        require(successful(report.get('core_build')) and report['core_build'].get('argv') ==
                ['lake', 'build', *('+'+m+':olean' for m in registry['core_imports'])], 'RM policy core build failed')
        require(set(report.get('modules', {})) == {r['module'] for r in registry['modules']},
                'RM policy module inventory differs')

        def result_check(result, log, source_hash=None):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []),
                    'RM policy result failed')
            if source_hash is not None:
                require(result.get('source_sha256') == source_hash, 'RM policy source mismatch')
            require(result.get('log_sha256') == pb.sha(z.read(PREFIX+log)), 'RM policy log mismatch')

        for row in registry['modules']:
            result_check(report['modules'][row['module']], 'logs/'+row['module']+'.log', row['sha256'])
        result_check(report.get('smoke'), 'smoke.log', registry['smoke']['sha256'])
        names = [name for row in registry['modules'] for name in row['theorems']]
        expected_source = ('import AxiomInferPolicyProvider\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n').encode()
        require(z.read(PREFIX+'Audit.lean') == expected_source, 'RM policy axiom source differs')
        result_check(report.get('audit'), 'axioms.log')
        axioms = pb.parse_audit(z.read(PREFIX+'axioms.log').decode('utf-8'), names)
        require(axioms == report['audit'].get('axioms'), 'RM policy axiom report differs')
        require(report.get('round_trip_report_sha256') == pb.sha(z.read(nested+'rm-round-trip-audit.json')),
                'nested round trip report digest differs')
        with tempfile.TemporaryDirectory() as td:
            projected = Path(td)/'nested.zip'
            with zipfile.ZipFile(projected, 'w') as dst:
                dst.writestr('rm-round-trip-contracts.json', (root/trip_audit.REGISTRY).read_bytes())
                dst.writestr('rm-root-provider-audit-receipt.json', (root/'verification/rm-root-provider-audit-receipt.json').read_bytes())
                for name in members:
                    if name.startswith(nested):
                        dst.writestr(previous.PREFIX+name.removeprefix(nested), z.read(name))
            nested_receipt = previous.validate_archive(projected, root, expected_commit=expected_commit)
    return {'schema_version': 1, 'status': 'rm_policy_reference_kernel_checked',
            'native_l4': [], 'evidence_origin': 'user_supplied_github_actions_artifact',
            'remote_commit': expected_commit, 'run_id': RUN_ID, 'run_attempt': 1,
            'archive': ARCHIVE.as_posix(), 'archive_sha256': pb.digest(Path(archive)),
            'registry_sha256': pb.digest(root/audit.REGISTRY), 'source_context': registry['source_context'],
            'module_count': len(registry['modules']), 'theorem_count': len(names),
            'round_trip_theorem_count': nested_receipt['theorem_count'], 'toolchain': prior['toolchain']}


@cached_check
def check(root=pb.ROOT):
    receipt = validate_archive(root/ARCHIVE, root)
    require(receipt == pb.read(root/RECEIPT), 'RM policy receipt differs')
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

#!/usr/bin/env python3
"""Check historical Actions evidence against all bound source and dependency reports."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import tempfile
import zipfile

from . import audit_rm_convergence_provider as audit
from . import audit_rm_completion_provider as completion_audit
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import retain_rm_completion_provider_audit as previous
from .retain_integrated_audit import require, successful

ARCHIVE = Path('verification/evidence/round77-rm-convergence-provider-audit.zip')
RECEIPT = Path('verification/rm-convergence-provider-audit-receipt.json')
COMMIT = '64fcaccedc6fd0de67c6e5a740554f85c9537aea'
RUN_ID = 49045541186
PREFIX = 'local/rm-convergence-provider/'


@validation_scope
def validate_archive(archive, root=pb.ROOT, expected_commit=COMMIT):
    registry = audit.check(root)
    prior = previous.check(root)
    required = {'rm-convergence-provider-contracts.json', 'rm-completion-provider-audit-receipt.json'}
    required.update(PREFIX + p for p in ('rm-convergence-provider-audit.json', 'toolchain.json', 'core-build.log', 'Audit.lean', 'axioms.log'))
    required.update(PREFIX + 'logs/' + row['module'] + '.log' for row in registry['modules'])
    required.update(PREFIX + 'logs/' + Path(row['path']).stem + '.log' for row in registry['smokes'])
    nested = PREFIX + 'completion/'
    with zipfile.ZipFile(archive) as z:
        members = z.namelist()
        require(len(members) == len(set(members)), 'duplicate archive member')
        require(sum(x.file_size for x in z.infolist()) <= 64 * 1024**2, 'oversized convergence provider archive')
        require(z.testzip() is None, 'corrupt convergence provider archive')
        require({name for name in members if not name.startswith(nested)} == required,
                'RM convergence provider archive inventory differs')
        require(z.read('rm-convergence-provider-contracts.json') == (root/audit.REGISTRY).read_bytes(),
                'RM convergence provider registry differs')
        require(z.read('rm-completion-provider-audit-receipt.json') == (root/previous.RECEIPT).read_bytes(),
                'retained completion receipt differs')

        def read(name):
            return json.loads(z.read(PREFIX + name))

        report = read('rm-convergence-provider-audit.json')
        require(report.get('schema_version') == 1 and report.get('status') ==
                'rm_convergence_provider_reference_kernel_checked' and report.get('native_l4') == []
                and report.get('phase') == 'complete' and report.get('commit') == expected_commit and report.get('source_context') == registry['source_context'],
                'incomplete or incompatible convergence provider audit')
        require(report.get('registry_sha256') == pb.digest(root/audit.REGISTRY), 'RM convergence provider registry digest differs')
        require(read('toolchain.json') == prior['toolchain'], 'RM convergence provider toolchain differs')
        require(successful(report.get('core_build')) and report['core_build'].get('argv') ==
                ['lake', 'build', *('+'+m+':olean' for m in registry['core_imports'])], 'RM convergence provider core build failed')
        require(set(report.get('modules', {})) == {r['module'] for r in registry['modules']},
                'RM convergence provider module inventory differs')

        def result_check(result, log, source_hash=None):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []),
                    'RM convergence provider result failed')
            if source_hash is not None:
                require(result.get('source_sha256') == source_hash, 'RM convergence provider source mismatch')
            require(result.get('log_sha256') == pb.sha(z.read(PREFIX+log)), 'RM convergence provider log mismatch')

        for row in registry['modules']:
            result_check(report['modules'][row['module']], 'logs/'+row['module']+'.log', row['sha256'])
        require(set(report.get('smokes', {})) == {r['path'] for r in registry['smokes']}, 'convergence provider smoke inventory differs')
        for row in registry['smokes']:
            result_check(report['smokes'][row['path']], 'logs/'+Path(row['path']).stem+'.log', row['sha256'])
        names = [name for row in registry['modules'] for name in row['theorems']]
        expected_source = ('import AxiomInferConvergenceProvider\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n').encode()
        require(z.read(PREFIX+'Audit.lean') == expected_source, 'RM convergence provider axiom source differs')
        result_check(report.get('audit'), 'axioms.log')
        axioms = pb.parse_audit(z.read(PREFIX+'axioms.log').decode('utf-8'), names)
        require(axioms == report['audit'].get('axioms'), 'RM convergence provider axiom report differs')
        require(report.get('completion_report_sha256') == pb.sha(z.read(nested+'rm-completion-provider-audit.json')),
                'nested completion report digest differs')
        with tempfile.TemporaryDirectory() as td:
            projected = Path(td)/'nested.zip'
            with zipfile.ZipFile(projected, 'w') as dst:
                dst.writestr('rm-completion-provider-contracts.json', (root/completion_audit.REGISTRY).read_bytes())
                dst.writestr('rm-position-provider-audit-receipt.json', (root/'verification/rm-position-provider-audit-receipt.json').read_bytes())
                for name in members:
                    if name.startswith(nested):
                        dst.writestr(previous.PREFIX+name.removeprefix(nested), z.read(name))
            nested_receipt = previous.validate_archive(projected, root, expected_commit=expected_commit)
    return {'schema_version': 1, 'status': 'rm_convergence_provider_reference_kernel_checked',
            'native_l4': [], 'evidence_origin': 'user_supplied_github_actions_artifact',
            'remote_commit': expected_commit, 'run_id': RUN_ID, 'run_attempt': 1,
            'archive': ARCHIVE.as_posix(), 'archive_sha256': pb.digest(Path(archive)),
            'registry_sha256': pb.digest(root/audit.REGISTRY), 'source_context': registry['source_context'],
            'module_count': len(registry['modules']), 'theorem_count': len(names),
            'completion_theorem_count': nested_receipt['theorem_count'], 'toolchain': prior['toolchain']}


@cached_check
def check(root=pb.ROOT):
    receipt = validate_archive(root/ARCHIVE, root)
    require(receipt == pb.read(root/RECEIPT), 'RM convergence provider receipt differs')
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

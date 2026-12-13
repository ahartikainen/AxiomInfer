#!/usr/bin/env python3
"""Check retained Round 64 reference-level evidence against the exact sources.

The supplied artifact is not a signed attestation. This verifies consistency,
not an independent rerun of the Lean kernel or native implementation evidence.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import zipfile

from . import audit_rm_provider as rp
from . import audit_provider as ap
from . import integrate_proofs as ip
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from .retain_integrated_audit import require, successful

ARCHIVE = Path('verification/evidence/round64-rm-provider-audit.zip')
RECEIPT = Path('verification/rm-provider-audit-receipt.json')
COMMIT = 'ac8617b6414130366937c0cb43b40fe70f2c9844'
RUN_ID = 48820470993
PREFIX = 'local/rm-provider/'


@validation_scope
def validate_archive(archive, root=pb.ROOT, *, expected_commit=COMMIT):
    registry = rp.check(root)
    base = ap.check(root)
    integrated = ip.check(root)
    rows = ip.select(integrated, ap.PROOF_IDS)
    required = {'rm-provider-contracts.json', 'provider-audit-receipt.json'}
    for sub, reg, report in (('', registry, 'rm-provider-audit.json'),
                             ('base-provider/', base, 'provider-audit.json')):
        required.update(PREFIX + sub + p for p in (report, 'toolchain.json', 'core-build.log',
                        'Audit.lean', 'axioms.log', 'smoke.log'))
        required.update(PREFIX + sub + 'logs/' + r['module'] + '.log' for r in reg['modules'])
    sub = 'base-provider/proofs/'
    required.update(PREFIX + sub + p for p in ('integration.json', 'Audit.lean', 'axioms.log'))
    required.update(PREFIX + sub + 'logs/' + r['id'] + '.log' for r in rows)
    lock = pb.read(root/'lake-manifest.json')
    toolchain = {'lean_revision': pb.LEAN_REV, 'packages': {p['name']: p['rev'] for p in lock['packages']}}

    with zipfile.ZipFile(archive) as z:
        require(len(z.infolist()) == len(required) and set(z.namelist()) == required,
                'RM provider archive inventory differs')
        require(sum(x.file_size for x in z.infolist()) <= 16 * 1024**2, 'oversized RM provider archive')
        require(z.testzip() is None, 'corrupt RM provider archive')
        require(z.read('rm-provider-contracts.json') == (root/rp.REGISTRY).read_bytes(), 'RM registry differs')
        require(z.read('provider-audit-receipt.json') == (root/'verification/provider-audit-receipt.json').read_bytes(),
                'HMC receipt differs')

        def read(name):
            return json.loads(z.read(PREFIX + name))

        def header(report, status, regpath):
            require(report.get('schema_version') == 1 and report.get('status') == status
                    and report.get('native_l4') == [] and report.get('commit') == expected_commit
                    and report.get('source_context') == registry['source_context'], 'incomplete or incompatible RM audit')
            require(report.get('registry_sha256') == pb.digest(root/regpath), 'audit registry digest differs')

        def result_check(result, row_hash, log):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []), 'provider result failed')
            require(result.get('source_sha256') == row_hash, 'provider source mismatch')
            require(result.get('log_sha256') == pb.sha(z.read(PREFIX + log)), 'provider log mismatch')

        def audit_check(result, sub, imports, names):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []), 'provider axiom audit failed')
            source = (imports + '\n' + '\n'.join('#print axioms '+n for n in names)+'\n').encode()
            require(z.read(PREFIX + sub + 'Audit.lean') == source, 'provider axiom source differs')
            log = z.read(PREFIX + sub + 'axioms.log')
            require(result.get('log_sha256') == pb.sha(log), 'provider axiom log mismatch')
            actual = pb.parse_audit(log.decode('utf-8'), names)
            require(actual == result.get('axioms'), 'provider axiom report differs')
            return actual

        def provider_report(sub, reg, regpath, filename, status, umbrella):
            report = read(sub + filename)
            header(report, status, regpath)
            require(read(sub + 'toolchain.json') == toolchain, 'provider toolchain mismatch')
            require(successful(report.get('core_build')) and report['core_build'].get('argv') ==
                    ['lake', 'build', *('+'+m+':olean' for m in reg['core_imports'])], 'provider core build failed')
            require(set(report.get('modules', {})) == {r['module'] for r in reg['modules']}, 'provider module inventory differs')
            for row in reg['modules']:
                result_check(report['modules'][row['module']], row['sha256'], sub+'logs/'+row['module']+'.log')
            result_check(report.get('smoke'), reg['smoke']['sha256'], sub+'smoke.log')
            audit_check(report.get('audit'), sub, 'import '+umbrella+'\n',
                        [n for row in reg['modules'] for n in row['theorems']])
            return report

        report = provider_report('', registry, rp.REGISTRY, 'rm-provider-audit.json',
                                 'rm_provider_reference_kernel_checked', 'AxIRMProvider')
        provider_report('base-provider/', base, ap.REGISTRY, 'provider-audit.json',
                        'provider_reference_kernel_checked', 'AxIProvider')
        require(report.get('base_provider_report_sha256') ==
                pb.sha(z.read(PREFIX+'base-provider/provider-audit.json')), 'base provider report digest differs')
        subset = read(sub+'integration.json')
        header(subset, 'subset_kernel_checked', ip.REGISTRY)
        require(subset.get('full') is False and set(subset.get('modules', {})) == {r['id'] for r in rows},
                'provider dependency inventory differs')
        for row in rows:
            result_check(subset['modules'][row['id']], row['integrated_sha256'], sub+'logs/'+row['id']+'.log')
        actual = audit_check(subset.get('audit'), sub, ''.join('import '+r['module']+'\n' for r in rows),
                             [n for row in rows for n in row['theorems']])
        require(actual == {k:v for row in rows for k,v in row['axioms'].items()}, 'provider dependency axioms differ')
    return {'schema_version': 1, 'status': 'rm_provider_reference_kernel_checked', 'native_l4': [],
            'evidence_origin': 'user_supplied_github_actions_artifact', 'remote_commit': expected_commit,
            'run_id': RUN_ID, 'run_attempt': 1, 'archive': ARCHIVE.as_posix(), 'archive_sha256': pb.digest(Path(archive)),
            'registry_sha256': pb.digest(root/rp.REGISTRY), 'source_context': registry['source_context'],
            'module_count': len(registry['modules']), 'theorem_count': sum(len(r['theorems']) for r in registry['modules']),
            'base_provider_theorem_count': sum(len(r['theorems']) for r in base['modules']), 'toolchain': toolchain}


@cached_check
def check(root=pb.ROOT):
    receipt = validate_archive(root/ARCHIVE, root)
    require(receipt == pb.read(root/RECEIPT), 'RM provider receipt differs')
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

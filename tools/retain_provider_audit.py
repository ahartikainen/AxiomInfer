#!/usr/bin/env python3
"""Validate the Round 62 supplied audit against its unchanged reference sources.

This is consistency checking of user-supplied evidence, not GitHub attestation.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import zipfile

from . import audit_provider as ap
from . import integrate_proofs as ip
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from .retain_integrated_audit import require, successful

ARCHIVE = Path('verification/evidence/round62-provider-audit.zip')
RECEIPT = Path('verification/provider-audit-receipt.json')
COMMIT = 'b77704dccc7815ec32ffa3d59820f30f4c535c08'
RUN_ID = 48721593868
PREFIX = 'local/provider/'


@validation_scope
def validate_archive(archive, root=pb.ROOT):
    registry = ap.check(root)
    proof_registry = ip.check(root)
    rows = ip.select(proof_registry, ap.PROOF_IDS)
    modules = registry['modules']
    names = [name for row in modules for name in row['theorems']]
    proof_names = [name for row in rows for name in row['theorems']]
    required = {'provider-contracts.json', 'integrated-audit-receipt.json',
                *(PREFIX + p for p in ('provider-audit.json', 'toolchain.json', 'core-build.log',
                    'Audit.lean', 'axioms.log', 'smoke.log', 'proofs/integration.json',
                    'proofs/Audit.lean', 'proofs/axioms.log')),
                *(PREFIX + 'logs/' + r['module'] + '.log' for r in modules),
                *(PREFIX + 'proofs/logs/' + r['id'] + '.log' for r in rows)}
    with zipfile.ZipFile(archive) as z:
        require(len(z.infolist()) == len(required) and set(z.namelist()) == required,
                'provider archive inventory differs')
        require(sum(x.file_size for x in z.infolist()) <= 16 * 1024**2, 'oversized provider archive')
        require(z.testzip() is None, 'corrupt provider archive')
        def read(name):
            return json.loads(z.read(PREFIX + name))
        require(z.read('provider-contracts.json') == (root/ap.REGISTRY).read_bytes(), 'provider registry differs')
        require(z.read('integrated-audit-receipt.json') == (root/'verification/integrated-audit-receipt.json').read_bytes(),
                'joint receipt differs')
        report = read('provider-audit.json')
        lock = pb.read(root/'lake-manifest.json')
        toolchain = {'lean_revision': pb.LEAN_REV, 'packages': {p['name']: p['rev'] for p in lock['packages']}}
        require(read('toolchain.json') == toolchain, 'provider toolchain mismatch')
        require(report.get('schema_version') == 1 and report.get('status') == 'provider_reference_kernel_checked'
                and report.get('native_l4') == [] and report.get('commit') == COMMIT
                and report.get('source_context') == registry['source_context'], 'incomplete or incompatible provider audit')
        require(report.get('registry_sha256') == pb.digest(root/ap.REGISTRY), 'provider registry digest differs')
        require(successful(report.get('core_build')) and report['core_build'].get('argv') ==
                ['lake', 'build', *('+'+m+':olean' for m in registry['core_imports'])], 'provider core build failed')
        def validate_result(result, row_hash, log):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []), 'provider result failed')
            require(result.get('source_sha256') == row_hash, 'provider source mismatch')
            require(result.get('log_sha256') == pb.sha(z.read(PREFIX + log)), 'provider log mismatch')
        require(set(report.get('modules', {})) == {r['module'] for r in modules}, 'provider module inventory differs')
        for row in modules:
            validate_result(report['modules'][row['module']], row['sha256'], 'logs/'+row['module']+'.log')
        validate_result(report.get('smoke'), registry['smoke']['sha256'], 'smoke.log')
        def validate_axioms(result, prefix, imports, targets):
            require(successful(result) and '-DwarningAsError=true' in result.get('argv', []), 'provider axiom audit failed')
            source = (imports + '\n' + '\n'.join('#print axioms '+n for n in targets)+'\n').encode()
            require(z.read(PREFIX + prefix + 'Audit.lean') == source, 'provider axiom source differs')
            log = z.read(PREFIX + prefix + 'axioms.log')
            require(result.get('log_sha256') == pb.sha(log), 'provider axiom log mismatch')
            parsed = pb.parse_audit(log.decode('utf-8'), targets)
            require(parsed == result.get('axioms'), 'provider axiom report differs')
            return parsed
        validate_axioms(report.get('audit'), '', 'import AxIProvider\n', names)
        subset = read('proofs/integration.json')
        require(subset.get('status') == 'subset_kernel_checked' and subset.get('full') is False
                and subset.get('native_l4') == [] and subset.get('commit') == COMMIT
                and subset.get('source_context') == registry['source_context']
                and subset.get('registry_sha256') == pb.digest(root/ip.REGISTRY), 'provider dependency evidence differs')
        require(set(subset.get('modules', {})) == {r['id'] for r in rows}, 'provider dependency inventory differs')
        for row in rows:
            validate_result(subset['modules'][row['id']], row['integrated_sha256'], 'proofs/logs/'+row['id']+'.log')
        actual = validate_axioms(subset.get('audit'), 'proofs/', ''.join('import '+r['module']+'\n' for r in rows), proof_names)
        require(actual == {k:v for row in rows for k,v in row['axioms'].items()}, 'provider dependency axioms differ')
    return {'schema_version': 1, 'status': 'provider_reference_kernel_checked', 'native_l4': [],
            'evidence_origin': 'user_supplied_github_actions_artifact', 'remote_commit': COMMIT,
            'run_id': RUN_ID, 'run_attempt': 1, 'archive': ARCHIVE.as_posix(), 'archive_sha256': pb.digest(Path(archive)),
            'registry_sha256': pb.digest(root/ap.REGISTRY), 'source_context': registry['source_context'],
            'module_count': len(modules), 'theorem_count': len(names), 'dependency_count': len(rows), 'toolchain': toolchain}


@cached_check
def check(root=pb.ROOT):
    receipt = validate_archive(root/ARCHIVE, root)
    require(receipt == pb.read(root/RECEIPT), 'provider receipt differs')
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

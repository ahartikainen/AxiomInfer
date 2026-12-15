#!/usr/bin/env python3
"""Consolidate same-run audit evidence without promoting certification gates.

The hosted replay collector remains responsible for validating its receipts.
This layer verifies the top-level provider receipt and regression transcript,
retains the raw dependency evidence, and inventories the final download.
"""
from __future__ import annotations

import argparse
import json
import os
import re
from pathlib import Path

from . import audit_rm_gaussian_provider as gaussian
from . import hosted_pre_rust as hosted
from . import native_foundation_audit as native
from . import native_mir_bridge as bridge

ROOT = hosted.ROOT


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def latest(directory, prefix, current):
    """Use only the latest available attempt from this exact workflow run."""
    candidates = []
    if directory.is_dir():
        for path in directory.iterdir():
            match = re.fullmatch(re.escape(prefix) + r'([1-9][0-9]*)', path.name)
            if path.is_dir() and match and 1 <= int(match[1]) <= current['attempt']:
                candidates.append((int(match[1]), path))
    if not candidates:
        raise ValueError('missing same-run artifact: ' + prefix)
    return max(candidates)


def verify_provider(directory, current):
    prefix = f"AxiomInfer-rm-gaussian-provider-audit-{current['commit']}-{current['run_id']}-"
    attempt, artifact = latest(directory, prefix, current)
    registry = gaussian.check(ROOT)
    registry_path = ROOT / gaussian.REGISTRY
    if hosted.digest(artifact / gaussian.REGISTRY.name) != hosted.digest(registry_path):
        raise ValueError('provider registry drift')
    # This file is historical retained evidence, not the current audit report.
    retained = Path('rm-convergence-provider-audit-receipt.json')
    if hosted.digest(artifact / retained) != hosted.digest(ROOT / 'verification' / retained):
        raise ValueError('retained convergence receipt drift')
    local = artifact / 'local/rm-gaussian-provider'
    report = read(local / 'rm-gaussian-provider-audit.json')
    if (report['schema_version'] != 1 or report['commit'] != current['commit']
            or report['source_context'] != registry['source_context']
            or report['registry_sha256'] != hosted.digest(registry_path)
            or report['native_l4'] != []
            or report['status'] != 'rm_gaussian_provider_reference_kernel_checked'
            or report['phase'] != 'complete'
            or read(local / 'toolchain.json') != hosted.expected_toolchain()):
        raise ValueError('incomplete or mismatched provider audit')
    if (report['core_build']['returncode'] != 0
            or report['convergence_report_sha256'] != hosted.digest(
                local / 'convergence/rm-convergence-provider-audit.json')):
        raise ValueError('provider dependency report mismatch')
    modules = {r['module']: r for r in registry['modules']}
    smokes = {r['path']: r for r in registry['smokes']}
    if set(report['modules']) != set(modules) or set(report['smokes']) != set(smokes):
        raise ValueError('provider module or smoke inventory mismatch')

    def checked(row, log, source=None):
        if type(row['returncode']) is not int or row['returncode'] != 0 or row.get('timeout') is not False:
            raise ValueError('unsuccessful provider process: ' + log.name)
        if hosted.digest(log) != row['log_sha256']:
            raise ValueError('provider log drift: ' + log.name)
        if source is not None and row['source_sha256'] != source:
            raise ValueError('provider source drift: ' + log.name)

    for name, row in report['modules'].items():
        checked(row, local / 'logs' / (name + '.log'), modules[name]['sha256'])
    for name, row in report['smokes'].items():
        checked(row, local / 'logs' / (Path(name).stem + '.log'), smokes[name]['sha256'])
    names = [name for row in registry['modules'] for name in row['theorems']]
    expected_source = ('import AxiomInferGaussianProvider\n\n'
                       + '\n'.join('#print axioms ' + name for name in names) + '\n')
    if (local / 'Audit.lean').read_text(encoding='utf-8') != expected_source:
        raise ValueError('provider axiom query drift')
    checked(report['audit'], local / 'axioms.log')
    actual = hosted.axiom_inventory((local / 'axioms.log').read_text(encoding='utf-8'), names)
    if actual != report['audit']['axioms']:
        raise ValueError('provider axiom inventory mismatch')
    return {'status': 'passed', 'attempt': attempt, 'artifact': artifact.name,
            'checked_theorems': len(actual), 'smokes': len(smokes),
            'scope': 'top-level Gaussian provider; dependency report hash checked, raw chain retained'}


def record_regression(directory, returncode):
    report = {'schema_version': 1, 'identity': hosted.identity(),
              'returncode': returncode, 'log_sha256': hosted.digest(directory / 'regression.log'),
              'native_report_sha256': hosted.digest(directory / 'native/native-report.json')
              if (directory / 'native/native-report.json').is_file() else None,
              'mir_bridge_sha256': hosted.digest(directory / 'native' / bridge.RECEIPT)
              if (directory / 'native' / bridge.RECEIPT).is_file() else None}
    hosted.write(directory / 'report.json', report)
    return report


def verify_regression(directory, current):
    prefix = f"AxiomInfer-regression-{current['run_id']}-"
    attempt, artifact = latest(directory, prefix, current)
    report = read(artifact / 'report.json')
    if (report['schema_version'] != 1 or report['identity'] != {**current, 'attempt': attempt}
            or type(report['returncode']) is not int
            or hosted.digest(artifact / 'regression.log') != report['log_sha256']):
        raise ValueError('regression receipt context or log mismatch')
    native_report = artifact / 'native/native-report.json'
    if report.get('native_report_sha256') is not None:
        if report['native_report_sha256'] != hosted.digest(native_report):
            raise ValueError('native candidate report hash mismatch')
    bridge_report = artifact / 'native' / bridge.RECEIPT
    if report.get('mir_bridge_sha256') is not None:
        if report['mir_bridge_sha256'] != hosted.digest(bridge_report):
            raise ValueError('MIR bridge report hash mismatch')
    result = {'status': 'passed' if report['returncode'] == 0 else 'incomplete',
              'attempt': attempt, 'artifact': artifact.name, 'returncode': report['returncode']}
    if report['returncode'] == 0:
        if report.get('native_report_sha256') is None:
            raise ValueError('successful regression is missing required native candidate evidence')
        result['native_candidate'] = native.verify(native_report.parent, {**current, 'attempt': attempt})
        if report.get('mir_bridge_sha256') is None:
            raise ValueError('successful regression is missing required MIR bridge evidence')
        result['mir_bridge'] = bridge.verify(bridge_report.parent, {**current, 'attempt': attempt})
    return result


def collect(bundle):
    current = hosted.identity()
    jobs = {k: os.environ[k] for k in ('MATRIX_RESULT', 'REGRESSION_RESULT', 'PROVIDER_RESULT') if k in os.environ}
    def inspect(fn):
        try:
            return fn()
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
            return {'status': 'missing_or_invalid', 'error': str(exc)}

    def pre_rust():
        summary = read(bundle / 'pre-rust-summary/summary.json')
        if summary['identity'] != current or summary['status'] not in ('passed', 'incomplete'):
            raise ValueError('pre-Rust summary context mismatch')
        if summary['native_l4'] != 0 or summary['ready_for_full_rust'] is not False:
            raise ValueError('pre-Rust summary overclaims certification')
        if summary['workflow_jobs'] != {k: v for k, v in jobs.items() if k != 'PROVIDER_RESULT'}:
            raise ValueError('pre-Rust summary job context mismatch')
        return {'status': summary['status'], 'registered_passed': summary['registered_passed'],
                'registered_cases': summary['registered_cases'], 'reference_passed': summary['reference_passed'],
                'reference_cases': summary['reference_cases'], 'checked_theorems': summary['checked_theorems'],
                'reference_theorems': summary['reference_theorems'],
                'audit_mode': summary.get('audit_mode', 'full'),
                'reused_cases': summary.get('reused_cases', 0),
                'reused_theorems': summary.get('reused_theorems', 0),
                'reused_suites': summary.get('reused_suites', []),
                'fresh_suites': summary.get('fresh_suites', []),
                'open_pre_rust_gates': summary['open_pre_rust_gates'],
                'deferred_case_count': summary['deferred_case_count']}

    results = {'pre_rust': inspect(pre_rust),
               'provider': inspect(lambda: verify_provider(bundle / 'provider-receipts', current)),
               'regression': inspect(lambda: verify_regression(bundle / 'regression-receipts', current))}
    # The bundle includes original receipts even on failure. Inventory all
    # evidence files (not the generated bundle manifest or Markdown summary).
    files = {}
    for folder in ('pre-rust-summary', 'pre-rust-receipts', 'provider-receipts', 'regression-receipts', 'history'):
        for path in sorted((bundle / folder).rglob('*')):
            if path.is_file():
                files[path.relative_to(bundle).as_posix()] = {'sha256': hosted.digest(path), 'bytes': path.stat().st_size}
    complete = (set(jobs) == {'MATRIX_RESULT', 'REGRESSION_RESULT', 'PROVIDER_RESULT'}
                and all(v == 'success' for v in jobs.values())
                and all(v['status'] == 'passed' for v in results.values()))
    report = {'schema_version': 1, 'identity': current,
              'status': 'passed' if complete else 'incomplete', 'workflow_jobs': jobs,
              'results': results, 'files': files, 'native_l4': 0, 'ready_for_full_rust': False}
    bundle.mkdir(parents=True, exist_ok=True)
    hosted.write(bundle / 'bundle.json', report)
    text = '\n'.join(['## Consolidated development evidence', '',
                      *[f"- {name}: {row['status']}" for name, row in results.items()], '',
                      f"Overall: {report['status']}. {len(files)} evidence files inventoried.",
                      'Download only the zip-AxiomInfer-development-evidence artifact. Verified uploads retain prior receipts for selective retries.',
                      'Reference evidence only: no certification gates or native L4 claims promoted.']) + '\n'
    (bundle / 'README.md').write_text(text, encoding='utf-8')
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a', encoding='utf-8') as stream:
            stream.write(text)
    print(text)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    r = sub.add_parser('record-regression')
    r.add_argument('--out', type=Path, required=True)
    r.add_argument('--returncode', type=int, required=True)
    c = sub.add_parser('collect')
    c.add_argument('--bundle', type=Path, required=True)
    c.add_argument('--allow-incomplete', action='store_true', help='report verification independently of artifact collection')
    args = parser.parse_args()
    if args.command == 'record-regression':
        record_regression(args.out, args.returncode)
        return 0
    return int(collect(args.bundle)['status'] != 'passed' and not args.allow_incomplete)


if __name__ == '__main__':
    raise SystemExit(main())

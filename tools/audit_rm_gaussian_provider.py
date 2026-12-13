#!/usr/bin/env python3
"""Joint audit of convergent finite Gaussian tapes and model-bound refresh.

This separate extension keeps the historical RMHMC registry and all integrated
proof evidence byte-stable. Only reference-level obligations are claimed.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import time

from . import integrate_proofs as ip
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import audit_rm_convergence_provider as convergence_audit
from . import retain_rm_convergence_provider_audit as retained

ROOT = pb.ROOT
REGISTRY = Path('verification/rm-gaussian-provider-contracts.json')
MODULES = ('AxiomInferGaussianProvider.Trial', 'AxiomInferGaussianProvider.Tape', 'AxiomInferGaussianProvider.Vector', 'AxiomInferGaussianProvider.Model', 'AxiomInferGaussianProvider')
CORE = ('AxiomInfer.MCMC.HMC.GeneratedMomentum',)
SMOKES = (Path('tests/RMGaussianSeriesSmoke.lean'), Path('tests/RMGaussianProviderSmoke.lean'))


@validation_scope
def expected(root=ROOT):
    prior = retained.check(root)
    # The retained chain verifies these registries. Read them for collision
    # checks without recursively repeating the same evidence verification.
    seen = {r['theorem'] for r in pb.read(root/'verification/proofs.json')['theorems']}
    for name in ('integrated-proofs', 'provider-contracts', 'rm-provider-contracts',
                 'rm-root-provider-contracts', 'rm-round-trip-contracts', 'rm-policy-contracts', 'rm-stable-provider-contracts', 'rm-position-provider-contracts', 'rm-completion-provider-contracts', 'rm-convergence-provider-contracts'):
        seen.update(n for row in pb.read(root/f'verification/{name}.json')['modules'] for n in row['theorems'])
    paths = {ip.module_path(m) for m in MODULES}
    actual = {p.relative_to(root) for p in (root/'AxiomInferGaussianProvider').rglob('*.lean')}
    actual.add(Path('AxiomInferGaussianProvider.lean'))
    if actual != paths:
        raise ValueError('RM Gaussian provider module inventory differs')
    rows = []
    for mod in MODULES:
        path = ip.module_path(mod)
        code = (root/path).read_text(encoding='utf-8')
        code = re.sub(r'/\-.*?\-/', '', code, flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        if re.search(r'\b(?:sorry|admit)\b|^\s*(?:axiom|constant|opaque)\s+\w', code, re.M):
            raise ValueError('unreviewed declaration: '+mod)
        names = re.findall(r'^theorem (\w+)', code, re.M)
        if names and re.findall(r'^namespace ([\w.]+)$', code, re.M) != ['AxiomInfer.Provider']:
            raise ValueError('unsupported RM Gaussian provider namespace: '+mod)
        targets = ['AxiomInfer.Provider.'+n for n in names]
        if len(set(targets)) != len(targets) or seen.intersection(targets):
            raise ValueError('RM Gaussian provider theorem name collision')
        seen.update(targets)
        rows.append({'module': mod, 'path': path.as_posix(), 'sha256': pb.digest(root/path), 'theorems': targets})
    return {'schema_version': 1, 'status': 'authored_requires_rm_gaussian_provider_audit', 'native_l4': [],
            'source_context': pb.context(root)[0], 'convergence_archive_sha256': prior['archive_sha256'],
            'convergence_registry_sha256': prior['registry_sha256'], 'core_imports': list(CORE), 'modules': rows,
            'smokes': [{'path': p.as_posix(), 'sha256': pb.digest(root/p)} for p in SMOKES]}


@cached_check
def check(root=ROOT):
    registry = expected(root)
    if registry != pb.read(root/REGISTRY):
        raise ValueError('RM Gaussian provider source registry differs')
    return registry


def audit(out, root=ROOT):
    start = time.monotonic()
    print("Validating retained evidence and source registry (initial pass)", flush=True)
    registry = check(root)
    initial_seconds = round(time.monotonic() - start, 3)
    print(f"Initial evidence validation: {initial_seconds}s", flush=True)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = {'schema_version': 1, 'status': 'incomplete', 'native_l4': [],
              'commit': pb.git(root, 'rev-parse', 'HEAD'), 'registry_sha256': pb.digest(root/REGISTRY),
              'source_context': registry['source_context'], 'modules': {}, 'audit': None, 'smokes': {},
              'phase': 'dependency_audit', 'initial_registry_check_seconds': initial_seconds}
    path = out/'rm-gaussian-provider-audit.json'
    pb.write(path, report)
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    try:
        pb.write(out/'toolchain.json', pb.verify_toolchain(root))
        # Rebuild the dependency chain rather than treating a historical
        # evidence receipt as a compiled library.
        base_out = out/'convergence'
        base = convergence_audit.audit(base_out, root)
        if base['status'] != 'rm_convergence_provider_reference_kernel_checked':
            raise RuntimeError('RM convergence provider dependency audit failed')
        report['convergence_report_sha256'] = pb.digest(base_out/'rm-convergence-provider-audit.json')
        report['phase'] = 'core_build'
        pb.write(path, report)
        report['core_build'] = pb.execute(['lake', 'build', *('+'+m+':olean' for m in CORE)],
                                         out/'core-build.log', 7200, root, env)
        pb.write(path, report)
        if report['core_build']['returncode'] != 0:
            raise RuntimeError('RM Gaussian provider core dependency build failed')
        build = out/'olean'
        build.mkdir()
        completion_out = base_out/'completion'
        position_out = completion_out/'position'
        stable_out = position_out/'stable'
        policy_out = stable_out/'policy'
        chain = [base_out, completion_out, position_out, stable_out, policy_out, policy_out/'round-trip', policy_out/'round-trip/root-provider',
                 policy_out/'round-trip/root-provider/rm-provider',
                 policy_out/'round-trip/root-provider/rm-provider/base-provider',
                 policy_out/'round-trip/root-provider/rm-provider/base-provider/proofs']
        env['LEAN_PATH'] = os.pathsep.join([str(build), *(str(p/'olean') for p in chain),
                                          *filter(None, [env.get('LEAN_PATH', '')])])
        cmd = ['lake', 'env', 'lean', '--root='+str(root.resolve()), '-DwarningAsError=true', '-j', '2']
        report['phase'] = 'module_build'
        pb.write(path, report)
        for row in registry['modules']:
            dest = build/ip.module_path(row['module']).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            log = out/'logs'/(row['module']+'.log')
            result = pb.execute([*cmd, '-o', str(dest), str(root/row['path'])], log, 1200, root, env)
            report['modules'][row['module']] = dict(result, log_sha256=pb.digest(log), source_sha256=row['sha256'])
            pb.write(path, report)
            if result['returncode'] != 0 or not dest.is_file():
                raise RuntimeError('RM Gaussian provider module failed: '+row['module'])
        names = [n for row in registry['modules'] for n in row['theorems']]
        audit_source = out/'Audit.lean'
        audit_source.write_text('import AxiomInferGaussianProvider\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n', encoding='utf-8')
        log = out/'axioms.log'
        acmd = ['lake', 'env', 'lean', '--root='+str(out), '-DwarningAsError=true', '-j', '2']
        report['phase'] = 'axiom_audit'
        pb.write(path, report)
        result = pb.execute([*acmd, str(audit_source)], log, 600, root, env)
        report['audit'] = dict(result, log_sha256=pb.digest(log))
        if result['returncode'] != 0:
            raise RuntimeError('RM Gaussian provider axiom audit failed')
        report['audit']['axioms'] = pb.parse_audit(log.read_text(encoding='utf-8'), names)
        report['phase'] = 'smoke_checks'
        pb.write(path, report)
        for smoke in registry['smokes']:
            smoke_log = out/'logs'/(Path(smoke['path']).stem+'.log')
            result = pb.execute([*cmd, str(root/smoke['path'])], smoke_log, 1200, root, env)
            report['smokes'][smoke['path']] = dict(result, log_sha256=pb.digest(smoke_log), source_sha256=smoke['sha256'])
            pb.write(path, report)
            if result['returncode'] != 0:
                raise RuntimeError('RM Gaussian provider smoke failed: '+smoke['path'])
        report['phase'] = 'final_registry_check'
        pb.write(path, report)
        print("Revalidating retained evidence and source registry (fresh final pass)", flush=True)
        start = time.monotonic()
        if check(root) != registry:
            raise ValueError('RM Gaussian provider sources changed during audit')
        report['final_registry_check_seconds'] = round(time.monotonic() - start, 3)
        print(f"Final evidence validation: {report['final_registry_check_seconds']}s", flush=True)
        report['phase'] = 'complete'
        report['status'] = 'rm_gaussian_provider_reference_kernel_checked'
    except (ValueError, RuntimeError, OSError) as exc:
        report['error'] = str(exc)
    finally:
        pb.write(path, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('check')
    sub.add_parser('refresh-registry')
    a = sub.add_parser('audit')
    a.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    if args.command == 'refresh-registry':
        result = expected()
        pb.write(ROOT/REGISTRY, result)
    elif args.command == 'check':
        result = check()
    else:
        result = audit(args.out)
        print(result['status'])
        return 0 if result['status'] == 'rm_gaussian_provider_reference_kernel_checked' else 1
    print(result['status'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

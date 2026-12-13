#!/usr/bin/env python3
"""Audit the model-bound provider and executable interval-HMC adapter.

This is an opt-in Lean library. It does not assert an AxA native implementation
or close any native L4 gate. Recheck only its dependency-closed proof subset.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re

from . import integrate_proofs as ip
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import retain_integrated_audit as retained

ROOT = pb.ROOT
REGISTRY = Path('verification/provider-contracts.json')
MODULES = ('AxIProvider.Contracts', 'AxIProvider.IntervalHMC', 'AxIProvider')
PROOF_IDS = ('bank2-provider-gradient-transport', 'bank2-provider-hvp-transport',
             'bank2-provider-gradient-directional-error', 'bank2-provider-hvp-directional-error')
CORE = ('AxiomInfer.MCMC.HMC.Specification', 'AxiomInfer.MCMC.HMC.IntervalTrajectory')
SMOKE = Path('tests/ProviderSmoke.lean')


@validation_scope
def expected(root=ROOT):
    joint = retained.check(root)
    registry = ip.check(root)
    rows = ip.select(registry, PROOF_IDS)
    seen = {n for r in registry['modules'] for n in r['theorems']}
    seen.update(r['theorem'] for r in pb.read(root/'verification/proofs.json')['theorems'])
    module_rows = []
    expected_paths = {ip.module_path(m) for m in MODULES}
    actual = {p.relative_to(root) for p in (root/'AxIProvider').rglob('*.lean')}
    actual.add(Path('AxIProvider.lean'))
    if actual != expected_paths:
        raise ValueError('provider module inventory differs')
    for mod in MODULES:
        path = ip.module_path(mod)
        text = (root/path).read_text(encoding='utf-8')
        code = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        if re.search(r'\b(?:sorry|admit)\b|^\s*(?:axiom|constant|opaque)\s+\w', code, re.M):
            raise ValueError('unreviewed declaration: '+mod)
        ns = re.findall(r'^namespace ([\w.]+)$', code, re.M)
        names = re.findall(r'^theorem (\w+)', code, re.M)
        if names and ns != ['AxiomInfer.Provider']:
            raise ValueError('unsupported provider namespace: '+mod)
        targets = ['AxiomInfer.Provider.'+n for n in names]
        if len(set(targets)) != len(targets) or seen.intersection(targets):
            raise ValueError('provider theorem name collision')
        seen.update(targets)
        module_rows.append({'module': mod, 'path': path.as_posix(), 'sha256': pb.digest(root/path),
                            'theorems': targets})
    imports = sorted({m for row in rows for m in row['core_imports']} | set(CORE))
    return {'schema_version': 1, 'status': 'authored_requires_provider_audit', 'native_l4': [],
            'source_context': pb.context(root)[0], 'joint_archive_sha256': joint['archive_sha256'],
            'integrated_registry_sha256': joint['registry_sha256'],
            'proof_ids': [r['id'] for r in rows], 'core_imports': imports, 'modules': module_rows,
            'smoke': {'path': SMOKE.as_posix(), 'sha256': pb.digest(root/SMOKE)}}


@cached_check
def check(root=ROOT):
    registry = expected(root)
    if registry != pb.read(root/REGISTRY):
        raise ValueError('provider source registry differs')
    return registry


def audit(out, root=ROOT):
    registry = check(root)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = {'schema_version': 1, 'status': 'incomplete', 'native_l4': [],
              'commit': pb.git(root, 'rev-parse', 'HEAD'), 'registry_sha256': pb.digest(root/REGISTRY),
              'source_context': registry['source_context'], 'modules': {}, 'audit': None, 'smoke': None}
    path = out/'provider-audit.json'
    pb.write(path, report)
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    try:
        pb.write(out/'toolchain.json', pb.verify_toolchain(root))
        report['core_build'] = pb.execute(['lake', 'build', *('+'+m+':olean' for m in registry['core_imports'])],
                                           out/'core-build.log', 7200, root, env)
        if report['core_build']['returncode'] != 0:
            raise RuntimeError('provider core dependency build failed')
        staged = ip.check(root)
        proof_out = out/'proofs'
        prior = ip.compile_modules(staged, proof_out, root=root, rows=ip.select(staged, PROOF_IDS), env=env)
        if prior['status'] != 'subset_kernel_checked' or set(prior['modules']) != set(registry['proof_ids']):
            raise RuntimeError('provider proof dependencies did not pass')
        build = proof_out/'olean'
        env['LEAN_PATH'] = os.pathsep.join([str(build), *filter(None, [env.get('LEAN_PATH', '')])])
        cmd = ['lake', 'env', 'lean', '--root='+str(root.resolve()), '-DwarningAsError=true', '-j', '2']
        for row in registry['modules']:
            dest = build/ip.module_path(row['module']).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            log = out/'logs'/(row['module']+'.log')
            result = pb.execute([*cmd, '-o', str(dest), str(root/row['path'])], log, 600, root, env)
            report['modules'][row['module']] = dict(result, log_sha256=pb.digest(log), source_sha256=row['sha256'])
            pb.write(path, report)
            if result['returncode'] != 0 or not dest.is_file():
                raise RuntimeError('provider module failed: '+row['module'])
        names = [n for row in registry['modules'] for n in row['theorems']]
        audit_source = out/'Audit.lean'
        audit_source.write_text('import AxIProvider\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n', encoding='utf-8')
        log = out/'axioms.log'
        # Audit source lives in the output directory, which may be outside the repo.
        acmd = ['lake', 'env', 'lean', '--root='+str(out), '-DwarningAsError=true', '-j', '2']
        result = pb.execute([*acmd, str(audit_source)], log, 600, root, env)
        report['audit'] = dict(result, log_sha256=pb.digest(log))
        if result['returncode'] != 0:
            raise RuntimeError('provider axiom audit failed')
        report['audit']['axioms'] = pb.parse_audit(log.read_text(encoding='utf-8'), names)
        smoke_log = out/'smoke.log'
        result = pb.execute([*cmd, str(root/SMOKE)], smoke_log, 600, root, env)
        report['smoke'] = dict(result, log_sha256=pb.digest(smoke_log), source_sha256=registry['smoke']['sha256'])
        if result['returncode'] != 0:
            raise RuntimeError('provider executable smoke failed')
        if check(root) != registry:
            raise ValueError('provider sources changed during audit')
        report['status'] = 'provider_reference_kernel_checked'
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
        return 0 if result['status'] == 'provider_reference_kernel_checked' else 1
    print(result['status'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

#!/usr/bin/env python3
"""Joint audit of fixed-policy RMHMC transitions.

This separate extension keeps the historical RMHMC registry and all integrated
proof evidence byte-stable. Only reference-level obligations are claimed.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re

from . import audit_rm_provider as rp
from . import audit_rm_root_provider as root_audit
from . import audit_provider as ap
from . import integrate_proofs as ip
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import audit_rm_round_trip as trip_audit
from . import retain_rm_round_trip_audit as retained

ROOT = pb.ROOT
REGISTRY = Path('verification/rm-policy-contracts.json')
MODULES = ('AxiomInferPolicyProvider.Execution', 'AxiomInferPolicyProvider.Policy', 'AxiomInferPolicyProvider.Model', 'AxiomInferPolicyProvider')
CORE = ('AxiomInfer.MCMC.RMHMC.GuardedRun', 'AxiomInfer.MCMC.RMHMC.PartialGuardFinish')
SMOKE = Path('tests/RMPolicySmoke.lean')


@validation_scope
def expected(root=ROOT):
    prior = retained.check(root)
    base = rp.check(root)
    integrated = ip.check(root)
    seen = {n for r in integrated['modules'] for n in r['theorems']}
    seen.update(r['theorem'] for r in pb.read(root/'verification/proofs.json')['theorems'])
    seen.update(n for row in ap.check(root)['modules'] for n in row['theorems'])
    seen.update(n for row in base['modules'] for n in row['theorems'])
    seen.update(n for row in root_audit.check(root)['modules'] for n in row['theorems'])
    seen.update(n for row in trip_audit.check(root)['modules'] for n in row['theorems'])
    paths = {ip.module_path(m) for m in MODULES}
    actual = {p.relative_to(root) for p in (root/'AxiomInferPolicyProvider').rglob('*.lean')}
    actual.add(Path('AxiomInferPolicyProvider.lean'))
    if actual != paths:
        raise ValueError('RM policy module inventory differs')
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
            raise ValueError('unsupported RM policy namespace: '+mod)
        targets = ['AxiomInfer.Provider.'+n for n in names]
        if len(set(targets)) != len(targets) or seen.intersection(targets):
            raise ValueError('RM policy theorem name collision')
        seen.update(targets)
        rows.append({'module': mod, 'path': path.as_posix(), 'sha256': pb.digest(root/path), 'theorems': targets})
    return {'schema_version': 1, 'status': 'authored_requires_rm_policy_audit', 'native_l4': [],
            'source_context': pb.context(root)[0], 'round_trip_archive_sha256': prior['archive_sha256'],
            'round_trip_registry_sha256': prior['registry_sha256'], 'core_imports': list(CORE), 'modules': rows,
            'smoke': {'path': SMOKE.as_posix(), 'sha256': pb.digest(root/SMOKE)}}


@cached_check
def check(root=ROOT):
    registry = expected(root)
    if registry != pb.read(root/REGISTRY):
        raise ValueError('RM policy source registry differs')
    return registry


def audit(out, root=ROOT):
    registry = check(root)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = {'schema_version': 1, 'status': 'incomplete', 'native_l4': [],
              'commit': pb.git(root, 'rev-parse', 'HEAD'), 'registry_sha256': pb.digest(root/REGISTRY),
              'source_context': registry['source_context'], 'modules': {}, 'audit': None, 'smoke': None}
    path = out/'rm-policy-audit.json'
    pb.write(path, report)
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    try:
        pb.write(out/'toolchain.json', pb.verify_toolchain(root))
        # Rebuild the dependency chain rather than treating a historical
        # evidence receipt as a compiled library.
        base_out = out/'round-trip'
        base = trip_audit.audit(base_out, root)
        if base['status'] != 'rm_round_trip_reference_kernel_checked':
            raise RuntimeError('RM round trip dependency audit failed')
        report['round_trip_report_sha256'] = pb.digest(base_out/'rm-round-trip-audit.json')
        report['core_build'] = pb.execute(['lake', 'build', *('+'+m+':olean' for m in CORE)],
                                         out/'core-build.log', 7200, root, env)
        pb.write(path, report)
        if report['core_build']['returncode'] != 0:
            raise RuntimeError('RM policy core dependency build failed')
        build = out/'olean'
        build.mkdir()
        env['LEAN_PATH'] = os.pathsep.join([str(build), str(base_out/'olean'),
                                          str(base_out/'root-provider/olean'),
                                          str(base_out/'root-provider/rm-provider/olean'),
                                          str(base_out/'root-provider/rm-provider/base-provider/proofs/olean'),
                                          *filter(None, [env.get('LEAN_PATH', '')])])
        cmd = ['lake', 'env', 'lean', '--root='+str(root.resolve()), '-DwarningAsError=true', '-j', '2']
        for row in registry['modules']:
            dest = build/ip.module_path(row['module']).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            log = out/'logs'/(row['module']+'.log')
            result = pb.execute([*cmd, '-o', str(dest), str(root/row['path'])], log, 1200, root, env)
            report['modules'][row['module']] = dict(result, log_sha256=pb.digest(log), source_sha256=row['sha256'])
            pb.write(path, report)
            if result['returncode'] != 0 or not dest.is_file():
                raise RuntimeError('RM policy module failed: '+row['module'])
        names = [n for row in registry['modules'] for n in row['theorems']]
        audit_source = out/'Audit.lean'
        audit_source.write_text('import AxiomInferPolicyProvider\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n', encoding='utf-8')
        log = out/'axioms.log'
        acmd = ['lake', 'env', 'lean', '--root='+str(out), '-DwarningAsError=true', '-j', '2']
        result = pb.execute([*acmd, str(audit_source)], log, 600, root, env)
        report['audit'] = dict(result, log_sha256=pb.digest(log))
        if result['returncode'] != 0:
            raise RuntimeError('RM policy axiom audit failed')
        report['audit']['axioms'] = pb.parse_audit(log.read_text(encoding='utf-8'), names)
        smoke_log = out/'smoke.log'
        result = pb.execute([*cmd, str(root/SMOKE)], smoke_log, 600, root, env)
        report['smoke'] = dict(result, log_sha256=pb.digest(smoke_log), source_sha256=registry['smoke']['sha256'])
        if result['returncode'] != 0:
            raise RuntimeError('RM policy executable smoke failed')
        if check(root) != registry:
            raise ValueError('RM policy sources changed during audit')
        report['status'] = 'rm_policy_reference_kernel_checked'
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
        return 0 if result['status'] == 'rm_policy_reference_kernel_checked' else 1
    print(result['status'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

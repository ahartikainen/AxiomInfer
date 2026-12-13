#!/usr/bin/env python3
"""Audit staged L4 reference lemmas independently of the model-provider chain.

This is not a native certificate. Each run builds in a fresh output directory,
checks pinned dependencies, source closure, exact theorem inventories and axioms.
The ordinary development workflow is not changed until the campaign is ready.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re

from . import proof_batch as pb

ROOT = pb.ROOT
REGISTRY = Path('verification/l4-campaign.json')
MODULES = tuple('AxiomInferL4Campaign.' + m for m in (
    'Interval', 'Elementary', 'RawSource', 'RawTape', 'Residual', 'Resampling', 'HMC'))
SMOKE = Path('tests/L4CampaignSmoke.lean')
PLANS = tuple(Path('verification') / (name + '.json') for name in (
    'levels', 'obligations', 'l4-coverage', 'l4-workplan', 'axiomad-reuse'))


def module_path(mod):
    if not pb.NAME.fullmatch(mod):
        raise ValueError(f'invalid module name: {mod}')
    return Path(mod.replace('.', '/') + '.lean')


def sources(root):
    """Topological order of actual repository imports, including the core.

    Mathlib and its packages are pinned and verified by verify_toolchain.
    Missing project imports are never silently treated as external packages.
    """
    ordered, active, seen = [], set(), set()

    def visit(mod):
        if mod in seen:
            return
        if mod in active:
            raise ValueError('cyclic source import: ' + mod)
        path = root / module_path(mod)
        if not path.is_file():
            if mod.startswith('AxiomInfer'):
                raise ValueError('missing project import: ' + mod)
            return
        active.add(mod)
        code = path.read_text(encoding='utf-8')
        for line in re.findall(r'(?m)^import[ \t]+([^\n]+)', code):
            for dep in line.split('--', 1)[0].split():
                visit(dep)
        active.remove(mod)
        seen.add(mod)
        ordered.append(mod)

    for mod in MODULES:
        visit(mod)
    return ordered


def expected(root=ROOT):
    files = {module_path(m) for m in MODULES}
    actual = {p.relative_to(root) for p in (root/'AxiomInferL4Campaign').rglob('*.lean')}
    if files != actual:
        raise ValueError('campaign module inventory differs')
    seen, rows = set(), []
    for mod in MODULES:
        path = module_path(mod)
        code = (root/path).read_text(encoding='utf-8')
        code = re.sub(r'/\-.*?\-/', '', code, flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        if re.search(r'\b(?:sorry|admit)\b|^\s*(?:axiom|constant|opaque)\s+\w', code, re.M):
            raise ValueError('unreviewed declaration: ' + mod)
        if re.findall(r'^namespace ([\w.]+)$', code, re.M) != ['AxiomInfer.Campaign']:
            raise ValueError('unexpected theorem namespace: ' + mod)
        targets = ['AxiomInfer.Campaign.' + n for n in re.findall(r'^theorem (\w+)', code, re.M)]
        if not targets or len(set(targets)) != len(targets) or seen.intersection(targets):
            raise ValueError('duplicate or empty theorem inventory: ' + mod)
        seen.update(targets)
        rows.append({'module': mod, 'path': path.as_posix(), 'sha256': pb.digest(root/path), 'theorems': targets})
    levels, obligations, coverage, workplan, reuse = [pb.read(root/p) for p in PLANS]
    scopes = {r['id']: r for r in levels['components']}
    goals = {r['id']: r for r in obligations['obligations']}
    if set(scopes) != {r['id'] for r in coverage['components']} or set(goals) != {r['id'] for r in coverage['obligations']} or set(goals) != {r['id'] for r in workplan['obligations']}:
        raise ValueError('L4 scope or obligation inventory differs')
    if levels['native_l4'] or any(r['native_evidence'] for r in coverage['components']):
        raise ValueError('review native certification before refreshing this reference-only campaign')
    gates = coverage['gates']
    if any(set(r['gate_status']) != set(gates) for r in coverage['components']):
        raise ValueError('L4 gate inventory differs')
    return {
        'schema_version': 1, 'status': 'staged_reference_campaign_not_native_l4',
        'native_l4': [], 'source_context': pb.context(root)[0],
        'planning_inputs': {p.as_posix(): pb.digest(root/p) for p in PLANS},
        'scope_count': len(scopes), 'obligation_count': len(goals),
        'open_gates': sum(v == 'open' for r in coverage['components'] for v in r['gate_status'].values()),
        'scopes': [{'id': r['id'], 'group': r['group'], 'baseline_level': scopes[r['id']]['level'],
                    'gate_status': r['gate_status']} for r in coverage['components']],
        'obligations': [{'id': r['id'], 'baseline_status': goals[r['id']]['status'],
                         'next_work': r['next_work'], 'status': 'open-for-l4'} for r in workplan['obligations']],
        'dependency_plan': [{'module': m, 'sha256': pb.digest(root/module_path(m))} for m in sources(root)],
        'modules': rows, 'smoke': {'path': SMOKE.as_posix(), 'sha256': pb.digest(root/SMOKE)},
        'provider_status': reuse['status'],
    }


def check(root=ROOT):
    registry = expected(root)
    if registry != pb.read(root/REGISTRY):
        raise ValueError('campaign registry differs from checkout')
    return registry


def audit(out, root=ROOT):
    registry = check(root)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    build = out/'olean'
    build.mkdir()
    report = {'status': 'incomplete', 'native_l4': [], 'phase': 'toolchain',
              'commit': pb.git(root, 'rev-parse', 'HEAD'), 'registry_sha256': pb.digest(root/REGISTRY),
              'source_context': registry['source_context'], 'modules': {}, 'axioms': {}}
    path = out/'l4-campaign-audit.json'
    pb.write(path, report)
    env = dict(os.environ)
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_PATH'] = os.pathsep.join([str(build), *filter(None, [env.get('LEAN_PATH', '')])])
    cmd = ['lake', 'env', 'lean', '--root='+str(root.resolve()), '-j', '1']
    try:
        pb.write(out/'toolchain.json', pb.verify_toolchain(root))
        report['phase'] = 'build'
        pb.write(path, report)
        core = [r['module'] for r in registry['dependency_plan'] if r['module'].startswith('AxiomInfer.')]
        # Lake handles compiled core dependencies. Extension modules are
        # rebuilt in a fresh directory, even when prior provider audits exist.
        report['core_build'] = pb.execute(['lake', 'build', *('+'+m+':olean' for m in core)],
                                          out/'core-build.log', 7200, root, env)
        pb.write(path, report)
        if report['core_build']['returncode'] != 0:
            raise RuntimeError('core dependency build failed')
        targets = {r['module']: r['theorems'] for r in registry['modules']}
        for row in registry['dependency_plan']:
            mod = row['module']
            if mod.startswith('AxiomInfer.'):
                continue
            source = root/module_path(mod)
            dest = (build/module_path(mod)).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            log = out/'logs'/(mod+'.log')
            result = pb.execute([*cmd, '-DwarningAsError=true', '-o', str(dest), str(source)], log, 1200, root, env)
            report['modules'][mod] = dict(result, source_sha256=row['sha256'], log_sha256=pb.digest(log))
            pb.write(path, report)
            if result['returncode'] != 0 or not dest.is_file():
                raise RuntimeError('module failed: '+mod)
            if mod not in targets:
                continue
            audit_source = out/(mod+'.lean')
            audit_source.write_text('import '+mod+'\n\n'+'\n'.join('#print axioms '+n for n in targets[mod])+'\n', encoding='utf-8')
            log = out/'logs'/(mod+'.axioms.log')
            result = pb.execute(['lake', 'env', 'lean', '--root='+str(out), '-j', '1', '-DwarningAsError=true', str(audit_source)], log, 600, root, env)
            report['axioms'][mod] = dict(result, log_sha256=pb.digest(log))
            pb.write(path, report)
            if result['returncode'] != 0:
                raise RuntimeError('axiom audit failed: '+mod)
            report['axioms'][mod]['axioms'] = pb.parse_audit(log.read_text(encoding='utf-8'), targets[mod])
            pb.write(path, report)
        report['phase'] = 'smoke'
        pb.write(path, report)
        log = out/'smoke.log'
        result = pb.execute([*cmd, '-DwarningAsError=true', str(root/SMOKE)], log, 600, root, env)
        report['smoke'] = dict(result, log_sha256=pb.digest(log))
        if result['returncode'] != 0:
            raise RuntimeError('campaign smoke failed')
        if check(root) != registry:
            raise ValueError('campaign sources changed during audit')
        pb.verify_toolchain(root)
        report['phase'] = 'complete'
        report['status'] = 'reference_campaign_kernel_checked'
    except (ValueError, RuntimeError, OSError) as exc:
        report['error'] = str(exc)
    finally:
        pb.write(path, report)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('check')
    sub.add_parser('refresh-registry')
    a = sub.add_parser('audit')
    a.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    if args.command == 'refresh-registry':
        result = expected()
        pb.write(ROOT/REGISTRY, result)
    elif args.command == 'check':
        result = check()
    else:
        result = audit(args.out)
        print(result['status'])
        return int(result['status'] != 'reference_campaign_kernel_checked')
    print(result['status'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

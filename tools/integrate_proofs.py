#!/usr/bin/env python3
"""Stage accepted proof-bank winners as an importable, separately audited library.

The core proof context is intentionally unchanged. The new module tree must pass
its own joint build and axiom audit before it can enter the default Lake target.
Historical candidate checks alone do not certify the integrated modules or L4.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import time

from . import proof_bank as bank
from . import proof_batch as pb
from .evidence_validation import cached_check, validation_scope
from . import proof_batch_resume as resume

ROOT = pb.ROOT
LIB = 'AxIProofs'
REGISTRY = Path('verification/integrated-proofs.json')
LEDGER = bank.DIRECTORY / 'l4-bank-progress-07.json'
IMPORT = re.compile(r'(?m)^import ([A-Za-z_][A-Za-z0-9_.]*)[ \t]*$')


def integrated_module(module):
    if not module.startswith('InferBatch.') or not pb.NAME.fullmatch(module):
        raise ValueError(f'unsupported proof bank module: {module}')
    return LIB + module[len('InferBatch'):]


def module_path(module):
    return Path(module.replace('.', '/') + '.lean')


@validation_scope
def expected(root=ROOT, ledger=LEDGER):
    """Use only context-matched, dependency-closed, audited winners."""
    ledger_path = resume.repo_file(root, str(ledger))
    data = pb.read(ledger_path)
    if data.get('schema_version') != 1 or not isinstance(data.get('proved'), dict):
        raise ValueError('invalid integration ledger')
    records = data['proved']
    _, problems, order = bank.check(root)
    valid = resume.valid_records(bank.MASTER.as_posix(), records, root)
    if not valid or valid != records:
        raise ValueError('integration ledger is empty, stale or not dependency-closed')
    core_names = {e['theorem'] for e in pb.read(root/'verification/proofs.json')['theorems']}
    modules = {problems[pid]['module']: integrated_module(problems[pid]['module']) for pid in valid}
    seen_names = set(core_names)
    rows, files = [], {}
    for pid in order:
        if pid not in valid:
            continue
        p, rec = problems[pid], valid[pid]
        if seen_names.intersection(p['theorems']):
            raise ValueError(f'library theorem name collision: {pid}')
        seen_names.update(p['theorems'])
        old = p['rendered'][rec['candidate']]['source']
        # Only ordinary import lines may change; declarations and proof terms
        # are copied verbatim, including namespace and AxA provenance.
        def replace(m):
            mod = m.group(1)
            if mod.startswith('InferBatch.'):
                if mod not in modules:
                    raise ValueError(f'missing promoted import: {mod}')
                return 'import ' + modules[mod] + m.group(0)[len('import '+mod):]
            return m.group(0)
        source = IMPORT.sub(replace, old)
        mod = modules[p['module']]
        path = module_path(mod)
        if path in files:
            raise ValueError(f'duplicate promoted path: {path}')
        files[path] = source.encode('utf-8')
        rows.append({'id': pid, 'group': p['group'], 'old_module': p['module'],
                     'module': mod, 'path': path.as_posix(), 'depends_on': p['depends_on'],
                     'core_imports': [m for m in p['imports'] if m.startswith('AxiomInfer.')],
                     'theorems': p['theorems'], 'candidate': rec['candidate'],
                     'fingerprint': rec['fingerprint'], 'candidate_sha256': rec['source_sha256'],
                     'integrated_sha256': pb.sha(files[path]), 'axioms': rec['axioms']})
    umbrella = ''.join('import '+r['module']+'\n' for r in rows).encode('utf-8')
    files[Path(LIB+'.lean')] = umbrella
    registry = {'schema_version': 1, 'status': 'staged_requires_joint_kernel_audit',
                'certification': 'no_native_l4',
                'source_ledger': ledger_path.relative_to(root.resolve()).as_posix(),
                'source_ledger_sha256': pb.digest(ledger_path), 'source_context': pb.context(root)[0],
                'umbrella_sha256': pb.sha(umbrella), 'modules': rows}
    return registry, files


def file_inventory(root):
    return set(p.relative_to(root) for p in (root/LIB).rglob('*.lean')) | (
        {Path(LIB+'.lean')} if (root/(LIB+'.lean')).is_file() else set())


def stage(root=ROOT, ledger=LEDGER):
    registry, files = expected(root, ledger)
    if file_inventory(root)-set(files):
        raise ValueError('unexpected integrated source files; refusing to overwrite inventory')
    for path, data in files.items():
        dest = root/path
        if dest.exists() and dest.read_bytes() != data:
            raise ValueError(f'refusing to overwrite edited integrated source: {path}')
    for path, data in files.items():
        dest = root/path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    pb.write(root/REGISTRY, registry)
    return registry


@cached_check
def check(root=ROOT):
    registry = pb.read(root/REGISTRY)
    reference, files = expected(root, Path(registry['source_ledger']))
    if registry != reference or file_inventory(root) != set(files):
        raise ValueError('integrated source registry or inventory differs')
    for path, data in files.items():
        if (root/path).read_bytes() != data:
            raise ValueError(f'integrated source differs from audited winner: {path}')
    return registry


def select(registry, only=()):
    modules = {r['id']: r for r in registry['modules']}
    wanted = set(only or modules)
    if not wanted <= set(modules):
        raise ValueError('unknown integrated proof IDs: '+str(sorted(wanted-set(modules))))
    selected = set(wanted)
    for row in reversed(registry['modules']):
        if row['id'] in selected:
            selected.update(row['depends_on'])
    return [r for r in registry['modules'] if r['id'] in selected]


def compile_modules(registry, out, *, root=ROOT, rows=None, lean=('lake','env','lean'), env=None,
                    budget_seconds=12600):
    """Compile relocated modules and audit their joint import in a fresh output tree.

    CLI uses a pinned Lake checkout. The parameterized Lean command is also
    useful for targeted offline developer pilots with prebuilt dependencies.
    """
    rows = registry['modules'] if rows is None else rows
    full = rows == registry['modules']
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    build = out/'olean'
    build.mkdir(exist_ok=False)
    deadline = time.monotonic()+budget_seconds
    environment = dict(os.environ if env is None else env)
    environment['LEAN_PATH'] = os.pathsep.join([str(build), *filter(None, [environment.get('LEAN_PATH','')])])
    report = {'schema_version': 1, 'status': 'incomplete', 'full': full,
              'commit': pb.git(root,'rev-parse','HEAD'), 'source_context': registry['source_context'],
              'registry_sha256': pb.digest(root/REGISTRY), 'modules': {}, 'audit': None,
              'native_l4': []}
    report_path = out/'integration.json'
    pb.write(report_path, report)
    try:
        for row in rows:
            path = root/row['path']
            dest = build/module_path(row['module']).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            log = out/'logs'/(row['id']+'.log')
            if pb.digest(path) != row['integrated_sha256']:
                raise ValueError(f'integrated source changed: {row["id"]}')
            result = pb.execute([*lean, '--root='+str(root.resolve()), '-DwarningAsError=true',
                                 '-j','2','-o',str(dest),str(path.resolve())],
                                log, min(600,max(0,deadline-time.monotonic())), root, environment)
            result['log_sha256'] = pb.digest(log)
            result['source_sha256'] = row['integrated_sha256']
            report['modules'][row['id']] = result
            pb.write(report_path, report)
            if result['returncode'] != 0 or not dest.is_file():
                raise RuntimeError(f'integrated module build failed: {row["id"]}')
        imports = ''.join('import '+r['module']+'\n' for r in rows)
        if full:
            source = root/(LIB+'.lean')
            if source.read_text(encoding='utf-8') != imports:
                raise ValueError('umbrella module changed')
            log = out/'logs'/'umbrella.log'
            result = pb.execute([*lean,'--root='+str(root.resolve()),'-DwarningAsError=true','-j','2',
                                 '-o',str(build/(LIB+'.olean')),str(source.resolve())],
                                log,min(600,max(0,deadline-time.monotonic())),root,environment)
            report['umbrella'] = result
            if result['returncode'] != 0 or not (build/(LIB+'.olean')).is_file():
                raise RuntimeError('joint umbrella build failed')
            imports = 'import '+LIB+'\n'
        names = [name for row in rows for name in row['theorems']]
        audit = out/'Audit.lean'
        audit.write_text(imports+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n', encoding='utf-8')
        log = out/'axioms.log'
        result = pb.execute([*lean,'--root='+str(out),'-DwarningAsError=true','-j','2',str(audit)],
                            log,min(600,max(0,deadline-time.monotonic())),root,environment)
        report['audit'] = dict(result, log_sha256=pb.digest(log))
        if result['returncode'] != 0:
            raise RuntimeError('joint axiom audit failed')
        actual = pb.parse_audit(log.read_text(encoding='utf-8',errors='replace'), names)
        expected_axioms = {k:v for row in rows for k,v in row['axioms'].items()}
        if actual != expected_axioms:
            raise ValueError('integrated axiom sets differ from accepted candidate evidence')
        report['audit']['axioms'] = actual
        if check(root) != registry:
            raise ValueError('integrated sources changed during audit')
        report['status'] = 'joint_kernel_checked' if full else 'subset_kernel_checked'
    except (ValueError, RuntimeError, OSError) as exc:
        report['error'] = str(exc)
    finally:
        pb.write(report_path, report)
    return report


def audit(out, root=ROOT):
    registry = check(root)
    toolchain = pb.verify_toolchain(root)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    pb.write(out/'toolchain.json', toolchain)
    imports = sorted({m for row in registry['modules'] for m in row['core_imports']})
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS','2')
    targets = ['+'+m+':olean' for m in imports]
    result = pb.execute(['lake','build',*targets],out/'core-build.log',7200,root,env)
    pb.write(out/'core-build.json',result)
    if result['returncode'] != 0:
        raise RuntimeError('targeted core build failed')
    return compile_modules(registry,out,root=root,env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command',required=True)
    s = sub.add_parser('stage')
    s.add_argument('--ledger',type=Path,default=LEDGER)
    sub.add_parser('check')
    a = sub.add_parser('audit')
    a.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    if args.command == 'stage':
        result = stage(ledger=args.ledger)
    elif args.command == 'check':
        result = check()
    else:
        result = audit(args.out)
        print(result['status'],len(result['modules']))
        return 0 if result['status']=='joint_kernel_checked' else 1
    print(result['status'],len(result['modules']))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

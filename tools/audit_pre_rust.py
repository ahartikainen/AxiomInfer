#!/usr/bin/env python3
"""Pre-Rust reference test inventory and a reproducible conformance audit.

The conformance audit never promotes a scope, even when every case passes.
The proof gate is separately reported as blocked until reviewed, concrete
reference/numerical obligations are discharged. Native L4 is not its purpose.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

from . import proof_batch as pb
from . import pre_rust_fixtures as fixtures
from . import pre_rust_plan as plan
from . import audit_l4_campaign as campaign

ROOT = pb.ROOT
REGISTRY = Path('verification/pre-rust/requirements.json')
INPUTS = (*campaign.PLANS, Path('verification/l4-campaign.json'),
          Path('verification/proofs.json'), Path('benchmarks/models.json'),
          Path('benchmarks/plan.md'), Path('docs/verification.md'),
          Path('docs/api.md'), Path('docs/execution.md'),
          Path('docs/pre-rust.md'), Path('tools/pre_rust_fixtures.py'), Path('tools/pre_rust_extended.py'),
          Path('tools/pre_rust_plan.py'), Path('tools/audit_pre_rust.py'),
          Path('tests/test_pre_rust.py'), Path('tests/test_pre_rust_models.py'),
          Path('verification/pre-rust/models.json'), Path('verification/pre-rust/deferred-cases.json'))


def indexed(rows):
    out = {r['id']: r for r in rows}
    if len(out) != len(rows):
        raise ValueError('duplicate registry identifier')
    return out


def dependency_plan(root, imports):
    """Topological source closure of actual test imports (not a guessed list)."""
    seen, active, result = set(), set(), []

    def visit(mod):
        path = campaign.module_path(mod)
        if mod in active:
            raise ValueError('cyclic reference import: '+mod)
        if mod in seen:
            return
        if not (root/path).is_file():
            if mod.startswith(('AxiomInfer', 'AxI')):
                raise ValueError('missing reference import: '+mod)
            return
        active.add(mod)
        for line in re.findall(r'(?m)^import[ \t]+([^\n]+)', (root/path).read_text(encoding='utf-8')):
            for dep in line.split('--',1)[0].split():
                visit(dep)
        active.remove(mod)
        seen.add(mod)
        result.append({'module': mod, 'path':path.as_posix(), 'sha256':pb.digest(root/path)})

    for mod in imports:
        visit(mod)
    return result


def expected(root=ROOT):
    fixtures.check(root)
    levels = indexed(pb.read(root/'verification/levels.json')['components'])
    coverage = indexed(pb.read(root/'verification/l4-coverage.json')['components'])
    obligations = indexed(pb.read(root/'verification/obligations.json')['obligations'])
    workplan = indexed(pb.read(root/'verification/l4-workplan.json')['obligations'])
    if set(levels) != set(coverage) or set(levels) != set(plan.SCOPES):
        raise ValueError('scope inventory differs from explicit test plan')
    if set(obligations) != set(workplan) or not set(plan.OBLIGATION_STAGE) <= set(obligations):
        raise ValueError('obligation inventory differs')
    groups = fixtures.cases()
    all_cases = indexed([c for rows in groups.values() for c,_ in rows])
    all_apis = {r['api'] for r in all_cases.values()}
    scopes = []
    for sid,level in levels.items():
        row=coverage[sid]
        apis,additional=plan.SCOPES[sid]
        if not set(apis) <= all_apis:
            raise ValueError('unknown fixture API in scope '+sid)
        # Do not infer proof closure from passing smoke tests or fixture links.
        scopes.append({'id':sid,'group':row['group'],'baseline_level':level['level'],
                       'scope':level['scope'],'limitations':level['limits'],
                       'required_theorems':level['required_theorems'],
                       'reference_sources':row['reference_sources'],
                       'related_fixture_ids':[c['id'] for c in all_cases.values() if c['api'] in apis],
                       'additional_required_checks':additional,
                       'reference_gate':row['gate_status']['reference-completeness'],
                       'numerical_gate':row['gate_status']['numerical-completeness'],
                       'readiness':'requires_reviewed_reference_evidence'})
    obligation_rows=[]
    for oid,o in obligations.items():
        obligation_rows.append({'id':oid,'area':o['area'],'baseline_status':o['status'],
            'stage':plan.OBLIGATION_STAGE.get(oid,'reference'), 'goal':o['goal'],
            'remaining':o.get('remaining',''), 'next_work':workplan[oid]['next_work'],
            'readiness':'native_only' if plan.OBLIGATION_STAGE.get(oid)=='native_only' else 'requires_review'})
    group_rows={}
    for group, rows in groups.items():
        path=fixtures.DIRECTORY/(group+'.lean')
        code=(root/path).read_text(encoding='utf-8')
        names=re.findall(r'(?m)^-- ([a-z]+-\d+):',code)
        if names != [r['id'] for r,_ in rows] or len(re.findall(r'(?m)^#guard ',code)) != len(rows):
            raise ValueError('fixture case/guard inventory differs: '+group)
        group_rows[group]={'path':path.as_posix(),'sha256':pb.digest(root/path),'case_count':len(rows),
                           'imports':list(fixtures.IMPORTS[group])}
    actual={p.relative_to(root) for p in (root/fixtures.DIRECTORY).glob('*.lean')}
    if actual != {Path(r['path']) for r in group_rows.values()}:
        raise ValueError('unexpected conformance test module')
    deferred=pb.read(root/'verification/pre-rust/deferred-cases.json')
    deferred_rows=indexed(deferred['cases'])
    reference_suites={k for k,v in plan.REMAINING_SUITES.items() if v[0]=='reference'}
    if set(r['suite'] for r in deferred_rows.values())!=reference_suites:
        raise ValueError('deferred reference acceptance suite mismatch')
    if any(r['status']!='blocked_reference_acceptance' or not r['input'] or not r['expected']
           for r in deferred_rows.values()):
        raise ValueError('invalid deferred acceptance case or promotion')
    # Model fixture and benchmark inputs are independently checked in Python.
    # They are not a claim that a general sampler runner already exists.
    return {'schema_version':1,'policy':'Test inventory only; a passed fixture is not a proof or a release decision.',
        'source_context':pb.context(root)[0],
        'input_hashes':{str(p):pb.digest(root/p) for p in INPUTS},
        'fixtures_sha256':pb.digest(root/fixtures.FIXTURES),'groups':group_rows,
        'scope_count':len(scopes),'obligation_count':len(obligation_rows),'case_count':len(all_cases),
        'deferred_case_count':len(deferred_rows),'deferred_case_ids':sorted(deferred_rows),
        'open_pre_rust_gates':sum(s[k]=='open' for s in scopes for k in ('reference_gate','numerical_gate')),
        'scopes':scopes,'obligations':obligation_rows,
        'remaining_suites':{k:{'stage':v[0],'acceptance_tests':v[1],'status':'planned_not_run'} for k,v in plan.REMAINING_SUITES.items()},
        'dependency_plan':dependency_plan(root,[m for ms in fixtures.IMPORTS.values() for m in ms]),
        'ready_for_full_rust':False,'native_l4':[]}


def check(root=ROOT):
    r=expected(root)
    if pb.read(root/REGISTRY)!=r:
        raise ValueError('pre-Rust requirements differ from current checkout')
    return r


def readiness(registry):
    # A release decision requires reviewed proof/contract closure; no receipt
    # format for those decisions has been approved yet. Fail closed even if
    # somebody edits the planning statuses to say the gates are closed.
    return {'status':'blocked_reference_review','ready_for_full_rust':False,
        'scope_count':registry['scope_count'],'obligation_count':registry['obligation_count'],
        'open_pre_rust_gates':registry['open_pre_rust_gates'],
        'reference_suites_pending':[k for k,v in registry['remaining_suites'].items() if v['stage']=='reference'],
        'native_suites_deferred':[k for k,v in registry['remaining_suites'].items() if v['stage']=='native'],
        'reason':'Test success is not reference/numerical proof closure. Reviewed closure evidence is required before promotion.'}


def audit(out, root=ROOT):
    """Build a fresh extension closure and execute each fixture file.

    The core Lake build may reuse the standard pinned Lake cache. No extension
    olean supplied by a proof artifact is trusted. The final result is limited
    to conformance tests; use existing proof audits for actual axiom evidence.
    """
    registry=check(root)
    out=out.resolve(); out.mkdir(parents=True,exist_ok=False)
    build=out/'olean'; build.mkdir()
    path=out/'pre-rust-audit.json'
    report={'phase':'incomplete','status':'incomplete','commit':pb.git(root,'rev-parse','HEAD'),
        'registry_sha256':pb.digest(root/REGISTRY),'source_context':registry['source_context'],
        'groups':{g:{'status':'not_run','case_count':v['case_count']} for g,v in registry['groups'].items()},
        'readiness':readiness(registry),'native_l4':[]}
    pb.write(path,report)
    env=dict(os.environ); env['LEAN_NUM_THREADS']='1'
    # Set exact local extension search prefix rather than trusting caller's
    # LEAN_PATH. Lake adds its own pinned package/core build paths.
    env['LEAN_PATH']=str(build)
    cmd=['lake','env','lean','--root='+str(root.resolve()),'-j','1']
    def run(argv,name,timeout):
        log=out/'logs'/name
        result=pb.execute(argv,log,timeout,root,env)
        if not log.is_file():
            raise RuntimeError('missing execution log: '+name)
        return dict(result,log=name,log_sha256=pb.digest(log))
    try:
        report['phase']='toolchain'; pb.write(path,report)
        report['toolchain']=pb.verify_toolchain(root)
        report['phase']='python'; pb.write(path,report)
        report['python']=run([sys.executable,'-m','unittest','discover','-s','tests','-v'],'python.log',1800)
        pb.write(path,report)
        if report['python']['returncode']!=0:
            raise RuntimeError('Python regression failed')
        report['phase']='build'; pb.write(path,report)
        core=[r['module'] for r in registry['dependency_plan'] if r['module'].startswith('AxiomInfer.')]
        report['core_build']=run(['lake','build',*('+'+m+':olean' for m in core)],'core.log',7200)
        pb.write(path,report)
        if report['core_build']['returncode']!=0:
            raise RuntimeError('core dependency build failed')
        report['extension_build']={}
        for row in registry['dependency_plan']:
            mod=row['module']
            if mod.startswith('AxiomInfer.'):
                continue
            dest=(build/row['path']).with_suffix('.olean'); dest.parent.mkdir(parents=True,exist_ok=True)
            r=run([*cmd,'-DwarningAsError=true','-o',str(dest),str(root/row['path'])],mod+'.log',1200)
            report['extension_build'][mod]=dict(r,source_sha256=row['sha256'])
            pb.write(path,report)
            if r['returncode']!=0 or not dest.is_file():
                raise RuntimeError('extension build failed: '+mod)
        report['phase']='fixtures'; pb.write(path,report)
        # Keep going across independent suites and report missing/failed groups.
        for group,row in registry['groups'].items():
            r=run([*cmd,'-DwarningAsError=true',str(root/row['path'])],group+'.log',900)
            report['groups'][group]=dict(r,source_sha256=row['sha256'],case_count=row['case_count'],
                status='passed' if r['returncode']==0 and not r['timeout'] else 'failed')
            pb.write(path,report)
        if check(root)!=registry:
            raise ValueError('pre-Rust sources changed during audit')
        pb.verify_toolchain(root)
        report['phase']='complete'
        report['status']='reference_fixtures_passed' if all(r['status']=='passed' for r in report['groups'].values()) else 'fixture_failures'
    except (ValueError,RuntimeError,OSError,subprocess.SubprocessError) as exc:
        report['error']=str(exc)
    finally:
        report['passed_cases']=sum(r['case_count'] for r in report['groups'].values() if r['status']=='passed')
        pb.write(path,report)
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='command',required=True)
    sub.add_parser('refresh-registry')
    sub.add_parser('check')
    s=sub.add_parser('status'); s.add_argument('--require-ready',action='store_true')
    a=sub.add_parser('audit'); a.add_argument('--out',type=Path,required=True)
    args=p.parse_args()
    if args.command=='refresh-registry':
        r=expected(); pb.write(ROOT/REGISTRY,r)
    elif args.command=='audit':
        r=audit(args.out); print(r['status']); return int(r['status']!='reference_fixtures_passed')
    else:
        r=check()
    result=readiness(r)
    print(pb.canonical(result).decode())
    return int(args.command=='status' and args.require_ready and not result['ready_for_full_rust'])


if __name__=='__main__':
    raise SystemExit(main())

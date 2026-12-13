#!/usr/bin/env python3
"""Resumable, source-bound local replay of registered pre-Rust guard shards.

Builds the exact repository import closure once. Every cached olean, log and
passing shard is checked on resume. Shards retain every non-guard line and
exactly the selected original guard lines. No scope or native gate is promoted.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

from . import audit_pre_rust as pre
from .audit_warmup_reference import LEAN_REVISION, MATHLIB_REVISION, PACKAGE_REVISIONS, digest

PENDING = ('VIRun', 'Adaptive', 'Spectral')
CASE = re.compile(r'^-- ([a-z]+-\d+):')


def sha_text(s):
    return hashlib.sha256(s.encode('utf-8')).hexdigest()


def shards(text, size):
    if size < 1:
        raise ValueError('shard size must be positive')
    lines = text.splitlines(keepends=True)
    pairs = []
    for i, line in enumerate(lines):
        if m := CASE.match(line):
            if i+1 == len(lines) or not lines[i+1].startswith('#guard '):
                raise ValueError('case marker without a single-line guard')
            pairs.append((i, m.group(1)))
    guard_lines = {i+1 for i, _ in pairs}
    if guard_lines != {i for i, line in enumerate(lines) if line.lstrip().startswith('#guard ')}:
        raise ValueError('unregistered guard')
    if len({k for _, k in pairs}) != len(pairs) or not pairs:
        raise ValueError('missing or duplicate case IDs')
    for start in range(0, len(pairs), size):
        chosen = pairs[start:start+size]
        omit = {j for i, _ in pairs if (i, _) not in chosen for j in (i,i+1)}
        yield [k for _, k in chosen], ''.join(line for i,line in enumerate(lines) if i not in omit)


def pinned_environment():
    version = subprocess.check_output(['lean','--version'],text=True,timeout=30).strip()
    if 'version 4.36.0' not in version or LEAN_REVISION not in version:
        raise ValueError('unexpected Lean version')
    m = Path(os.environ['MATHLIB_ROOT'])
    def rev(p):
        return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True,timeout=30).strip()
    packages = {name:rev(m/'.lake/packages'/name) for name in PACKAGE_REVISIONS}
    if rev(m)!=MATHLIB_REVISION or packages!=PACKAGE_REVISIONS:
        raise ValueError('unexpected Mathlib/package revision')
    return {'lean':version,'mathlib':MATHLIB_REVISION,'packages':packages,'direct':True}


def cached_pass(row, expected, paths):
    """Never reuse a success receipt if any bound input or output differs."""
    if row.get('returncode') != 0:
        return False
    if any(row.get(k)!=v for k,v in expected.items()):
        raise ValueError('cached receipt input drift')
    for field,path in paths.items():
        if not path.is_file() or digest(path)!=row.get(field):
            raise ValueError(f'cached receipt artifact drift: {path}')
    return True


def replay(out, groups=PENDING, shard_size=4, module_timeout=1200, guard_timeout=1200,
           resume=False, max_seconds=None, root=pre.ROOT):
    root=root.resolve();out=out.resolve();reg=pre.check(root)
    if not groups or len(set(groups))!=len(groups) or not set(groups)<=set(reg['groups']):
        raise ValueError('invalid group selection')
    if min(shard_size,module_timeout,guard_timeout)<1 or (max_seconds is not None and max_seconds<=0):
        raise ValueError('invalid replay budgets')
    manifest={'registry_sha256':digest(root/pre.REGISTRY),'toolchain':pinned_environment(),
              'groups':list(groups),'shard_size':shard_size,'driver_sha256':digest(Path(__file__)),
              'core_warning_policy':'log','fixture_warning_policy':'error'}
    target=out/'report.json';build=out/'olean';derived=out/'shards';logs=out/'logs'
    expected={d['module']:d for d in reg['dependency_plan']}
    plan={g:list(shards((root/reg['groups'][g]['path']).read_text(),shard_size)) for g in groups}
    for g,ss in plan.items():
        if sum(len(ids) for ids,_ in ss)!=reg['groups'][g]['case_count']:
            raise ValueError('registered guard count changed: '+g)
    if resume:
        report=json.loads(target.read_text())
        if report['manifest']!=manifest: raise ValueError('cannot resume: manifest changed')
    else:
        out.mkdir(parents=True,exist_ok=False)
        for p in (build,derived,logs): p.mkdir()
        report={'manifest':manifest,'modules':{},'shards':{},'reference_only':True,
                'ready_for_full_rust':False,'native_l4':0,'status':'incomplete','passed_cases':0}
    deadline=None if max_seconds is None else time.monotonic()+max_seconds
    env=dict(os.environ);env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
    flags=['lean','--root='+str(root),'-j','1']
    validated=set()
    # Count only receipts validated in this invocation (or just freshly executed).
    def write():
        report['passed_cases']=sum(len(report['shards'][k]['ids']) for k in validated)
        report['groups']={g:{'passed_cases':sum(len(ids) for i,(ids,_) in enumerate(plan[g]) if f'{g}-{i:04d}' in validated),
                            'case_count':reg['groups'][g]['case_count']} for g in groups}
        tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');tmp.replace(target)
    def execute(args,log,timeout):
        if deadline is not None:
            remaining=deadline-time.monotonic()
            if remaining<=0: raise TimeoutError('overall local replay budget exhausted')
            timeout=min(timeout,remaining)
        start=time.monotonic()
        with log.open('wb') as stream:
            try: rc=subprocess.run(flags+args,cwd=root,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=timeout).returncode
            except subprocess.TimeoutExpired: rc=124
        return {'returncode':rc,'seconds':round(time.monotonic()-start,3),'log_sha256':digest(log)}
    report.pop('error',None);report['status']='incomplete';write()
    try:
        for group in groups:
            row=reg['groups'][group]
            for dep in pre.dependency_plan(root,row['imports']):
                name=dep['module'];dest=(build/dep['path']).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
                log=logs/(name+'.log');inputs={'source_sha256':dep['sha256']}
                if dep!=expected.get(name) or digest(root/dep['path'])!=dep['sha256']:
                    raise ValueError('module source drift: '+name)
                old=report['modules'].get(name,{})
                if cached_pass(old,inputs,{'olean_sha256':dest,'log_sha256':log}): continue
                if dest.exists(): dest.unlink()
                r=execute(['-o',str(dest),dep['path']],log,module_timeout)
                if r['returncode']==0:
                    if not dest.is_file(): raise ValueError('missing compiler output: '+name)
                    r['olean_sha256']=digest(dest)
                report['modules'][name]={**r,**inputs};write()
                print(name,r['returncode'],r['seconds'],flush=True)
                if r['returncode']!=0: raise RuntimeError('dependency build incomplete: '+name)
            if digest(root/row['path'])!=row['sha256']: raise ValueError('fixture source drift: '+group)
            for i,(ids,text) in enumerate(plan[group]):
                key=f'{group}-{i:04d}';path=derived/(key+'.lean');log=logs/(key+'.log')
                inputs={'ids':ids,'source_sha256':row['sha256'],'derived_sha256':sha_text(text)}
                old=report['shards'].get(key,{})
                if cached_pass(old,inputs,{'derived_sha256':path,'log_sha256':log}):
                    validated.add(key);write();continue
                path.write_text(text,encoding='utf-8')
                r=execute(['-DwarningAsError=true',str(path)],log,guard_timeout)
                report['shards'][key]={**r,**inputs}
                if r['returncode']==0: validated.add(key)
                write();print(key,r['returncode'],r['seconds'],flush=True)
                if r['returncode']!=0: raise RuntimeError('guard shard incomplete: '+key)
        if pre.check(root)!=reg: raise ValueError('registry changed during replay')
        report['status']='selected_groups_passed'
    except (OSError,ValueError,RuntimeError,subprocess.SubprocessError) as exc:
        report['error']=str(exc)
    finally: write()
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--group',action='append')
    p.add_argument('--shard-size',type=int,default=4);p.add_argument('--module-timeout',type=int,default=1200)
    p.add_argument('--guard-timeout',type=int,default=1200);p.add_argument('--resume',action='store_true')
    p.add_argument('--max-seconds',type=float)
    a=p.parse_args();r=replay(a.out,a.group or PENDING,a.shard_size,a.module_timeout,a.guard_timeout,a.resume,a.max_seconds)
    print(r['status'],r['passed_cases']);return int(r['status']!='selected_groups_passed')


if __name__=='__main__': raise SystemExit(main())

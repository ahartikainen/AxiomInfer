#!/usr/bin/env python3
"""Replay selected registered pre-Rust groups in a pinned offline Lean cache.

Every repository dependency is freshly built from its recorded source hash.
As in audit_pre_rust's Lake route, core warnings are logged, and fixture
warnings are errors. No result or readiness gate is promoted by this audit.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
from pathlib import Path

from . import audit_pre_rust as pre
from .audit_warmup_reference import LEAN_REVISION, MATHLIB_REVISION, PACKAGE_REVISIONS, digest


def replay(out, groups, module_timeout=1200, guard_timeout=900, root=pre.ROOT):
    root=root.resolve(); registry=pre.check(root)
    if not groups or len(groups)!=len(set(groups)) or not set(groups)<=set(registry['groups']):
        raise ValueError('unknown, empty or duplicate group selection')
    out=out.resolve();out.mkdir(parents=True,exist_ok=False);build=out/'olean';build.mkdir()
    report={'status':'incomplete','reference_only':True,'native_l4':0,'ready_for_full_rust':False,
            'registry_sha256':digest(root/pre.REGISTRY),'module_timeout':module_timeout,
            'guard_timeout':guard_timeout,'core_warning_policy':'log','fixture_warning_policy':'error',
            'groups':{g:{'status':'not_run','case_count':registry['groups'][g]['case_count']} for g in groups},
            'modules':{},'passed_cases':0}
    target=out/'report.json'
    def write():
        report['passed_cases']=sum(r['case_count'] for r in report['groups'].values() if r['status']=='passed')
        tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');tmp.replace(target)
    write()
    env=dict(os.environ);env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
    flags=['lean','--root='+str(root),'-j','1']
    def run(args,name,timeout):
        log=out/(name+'.log');start=time.monotonic()
        with log.open('wb') as stream:
            try: rc=subprocess.run(flags+args,cwd=root,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=timeout).returncode
            except subprocess.TimeoutExpired: rc=124
        return {'returncode':rc,'seconds':round(time.monotonic()-start,3),'log':log.name,'log_sha256':digest(log)}
    try:
        version=subprocess.check_output(['lean','--version'],text=True,timeout=30).strip()
        if LEAN_REVISION not in version or 'version 4.36.0' not in version: raise ValueError('unexpected Lean version')
        m=Path(env['MATHLIB_ROOT'])
        def rev(p): return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True,timeout=30).strip()
        packages={k:rev(m/'.lake/packages'/k) for k in PACKAGE_REVISIONS}
        if rev(m)!=MATHLIB_REVISION or packages!=PACKAGE_REVISIONS: raise ValueError('unexpected dependency revision')
        report['toolchain']={'lean':version,'mathlib':MATHLIB_REVISION,'packages':packages,'direct':True};write()
        expected_deps={d['module']:d for d in registry['dependency_plan']}
        for g in groups:
            row=registry['groups'][g];failure=None
            for dep in pre.dependency_plan(root,row['imports']):
                mod=dep['module'];dest=(build/dep['path']).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
                if dep!=expected_deps.get(mod) or digest(root/dep['path'])!=dep['sha256']: raise ValueError('dependency drift: '+mod)
                if mod in report['modules'] and report['modules'][mod]['returncode']==0 and dest.is_file(): continue
                if dest.exists(): dest.unlink()
                r=run(['-o',str(dest),dep['path']],mod,module_timeout)
                if r['returncode']==0 and not dest.is_file(): r['returncode']=1
                report['modules'][mod]={**r,'source_sha256':dep['sha256']};write()
                print(mod,r['returncode'],r['seconds'],flush=True)
                if r['returncode']!=0: failure=mod;break
            if failure: report['groups'][g].update(status='blocked_build',failed_module=failure)
            else:
                if digest(root/row['path'])!=row['sha256']: raise ValueError('fixture drift: '+g)
                r=run(['-DwarningAsError=true',row['path']],g,guard_timeout)
                report['groups'][g].update(**r,status='passed' if r['returncode']==0 else 'failed',source_sha256=row['sha256'])
            write()
        if pre.check(root)!=registry: raise ValueError('source context changed during replay')
        report['status']='selected_groups_passed' if all(r['status']=='passed' for r in report['groups'].values()) else 'selected_groups_incomplete'
    except (OSError,ValueError,RuntimeError,KeyError,subprocess.SubprocessError) as exc:
        report['error']=str(exc)
    finally: write()
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--group',action='append',required=True)
    p.add_argument('--module-timeout',type=int,default=1200);p.add_argument('--guard-timeout',type=int,default=900)
    a=p.parse_args()
    if min(a.module_timeout,a.guard_timeout)<=0: p.error('timeouts must be positive')
    r=replay(a.out,a.group,a.module_timeout,a.guard_timeout);print(r['status']);return int(r['status']!='selected_groups_passed')


if __name__=='__main__': raise SystemExit(main())

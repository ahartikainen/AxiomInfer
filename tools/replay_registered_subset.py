"""Replay an exact registered guard subset against a locally trusted cache.

This never regenerates fixture values, closes proof gates, or authenticates
external compiled artifacts. Use replay_pre_rust_shards for fresh builds.
"""
from __future__ import annotations
import argparse
import json
import os
import subprocess
import time
from pathlib import Path
from . import audit_pre_rust as pre
from .audit_warmup_reference import digest
from .replay_pre_rust_shards import CASE, shards, pinned_environment


def subset(text, selected):
    selected=list(selected)
    available=[ids[0] for ids,_ in shards(text,1)]
    if not selected or len(set(selected))!=len(selected) or not set(selected)<=set(available):raise ValueError('invalid case selection')
    lines=text.splitlines(keepends=True);omit=set();ids=[]
    for i,line in enumerate(lines):
        if m:=CASE.match(line):
            if m[1] in selected:ids.append(m[1])
            else:omit.update([i,i+1])
    return ids,''.join(line for i,line in enumerate(lines) if i not in omit)


def replay(out,group,selected,cache,receipt,timeout=300,root=pre.ROOT):
    root=root.resolve();cache=cache.resolve();out=out.resolve();reg=pre.check(root)
    row=reg['groups'][group];prior=json.loads(receipt.read_text());toolchain=pinned_environment()
    if toolchain!=prior['toolchain'] or digest(root/pre.REGISTRY)!=prior['registry_sha256']:raise ValueError('cache receipt context mismatch')
    deps={}
    for d in pre.dependency_plan(root,row['imports']):
        expected=prior['dependencies'][d['module']];src=root/d['path'];artifact=(cache/d['path']).with_suffix('.olean')
        if expected['source_sha256']!=d['sha256'] or digest(src)!=d['sha256'] or expected['olean_sha256']!=digest(artifact):raise ValueError('cache source or artifact drift: '+d['module'])
        deps[d['module']]=expected
    text=(root/row['path']).read_text();ids,code=subset(text,selected)
    if digest(root/row['path'])!=row['sha256']:raise ValueError('fixture drift')
    out.mkdir(parents=True,exist_ok=False);source=out/'Subset.lean';source.write_text(code);log=out/'subset.log'
    report={'policy':'Exact registered guard subset; locally trusted prior compiled closure, not a fresh closure or certification.','case_ids':ids,'group':group,'fixture_sha256':row['sha256'],'registry_sha256':digest(root/pre.REGISTRY),'source_sha256':digest(source),'cache_receipt_sha256':digest(receipt),'toolchain':toolchain,'dependencies':deps,'returncode':None,'passed_cases':0}
    target=out/'report.json'
    def save():target.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    save();env=dict(os.environ);env['LEAN_PATH']=str(cache)+os.pathsep+env.get('LEAN_PATH','');env['LEAN_NUM_THREADS']='1';start=time.monotonic()
    with log.open('wb') as f:
        try: rc=subprocess.run(['lean','--root='+str(root),'-j','1','-DwarningAsError=true',str(source)],cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout).returncode
        except subprocess.TimeoutExpired:rc=124
    report.update(returncode=rc,passed_cases=len(ids) if rc==0 else 0,seconds=round(time.monotonic()-start,3),log_sha256=digest(log));save();return report


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path,required=True);p.add_argument('--group',required=True);p.add_argument('--case',action='append',required=True);p.add_argument('--cache',type=Path,required=True);p.add_argument('--receipt',type=Path,required=True);p.add_argument('--timeout',type=int,default=300);a=p.parse_args()
    r=replay(a.out,a.group,a.case,a.cache,a.receipt,a.timeout);print(r['returncode'],r['passed_cases']);return int(r['returncode']!=0)

if __name__=='__main__':raise SystemExit(main())

"""Audit the Round 86 finite reference extensions, without promoting any gate.

Default rebuilds the previous reference dependency audit. --reuse-adaptive and
--reuse-base refer to locally trusted earlier audits, not authenticated uploads.
Every new module is compiled fresh and every new guard is executed.
"""
from __future__ import annotations
import argparse
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from . import audit_adaptive_reference as adaptive
from . import audit_consolidated_reference as base
from . import audit_pre_rust as pre
from . import round86_cases as cases
from .audit_warmup_reference import digest

ROOT=cases.ROOT
SOURCES=tuple(Path('AxiomInferPreRustReference')/(n+'.lean') for n in ('StoppedWindow','AdaptiveCheckpoint','TrustBoundary'))
CATEGORY=Path('AxiomInfer/Probability/Categorical.lean')


def audit(out,direct=False,reuse_adaptive=None,reuse_base=None):
    out=out.resolve();out.mkdir(parents=True,exist_ok=False)
    build=out/'olean';build.mkdir()
    report={'round':86,'status':'incomplete','reference_only':True,'native_l4':0,'ready_for_full_rust':False,'logs':{},'checked_theorems':0,'passed_cases':0}
    target=out/'validation.json'
    def write(): target.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    def execute(args,name,timeout=600):
        log=out/(name+'.log')
        try:
            with log.open('wb') as f: rc=subprocess.run(args,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout).returncode
        except subprocess.TimeoutExpired: rc=124
        report['logs'][name]={'returncode':rc,'sha256':digest(log)};write()
        if rc: raise RuntimeError(f'{name} failed ({rc})')
        return log.read_text()
    write()
    try:
        reg=pre.check(ROOT);report['registry_sha256']=digest(ROOT/pre.REGISTRY);report['open_pre_rust_gates']=reg['open_pre_rust_gates']
        code,data=cases.build();rows=json.loads(data)['cases'];ids=re.findall(r'(?m)^-- (round86-\d+):',code)
        if cases.TEST.read_text()!=code or cases.DATA.read_text()!=data or ids!=[x['id'] for x in rows] or len(ids)!=len(set(ids)) or len(ids)!=len(re.findall(r'(?m)^#guard ',code)):
            raise ValueError('fixture drift')
        if any(not set(row['related_acceptance'])<=set(reg['deferred_case_ids']) for row in rows):raise ValueError('unknown acceptance ID')
        names=base.theorem_names('\n'.join((ROOT/p).read_text() for p in SOURCES));source='\n'.join((ROOT/p).read_text() for p in SOURCES)
        if not names or len(names)!=len(set(names)) or re.search(r'\b(sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',source,flags=re.S)):raise ValueError('placeholder or duplicate theorem')
        inputs=[*SOURCES,CATEGORY,cases.TEST.relative_to(ROOT),cases.DATA.relative_to(ROOT),Path('tools/round86_cases.py'),Path('tools/audit_round86.py')]
        report['source_sha256']={p.as_posix():digest(ROOT/p) for p in inputs};report['test_cases']=len(rows);report['theorem_count']=len(names);write()
        fresh=reuse_adaptive is None
        if fresh:
            if reuse_base is not None:raise ValueError('reuse-base requires reuse-adaptive')
            prev=out/'prior';pr=adaptive.audit(prev,direct);brdir=prev/'base'
        else:
            if reuse_base is None:raise ValueError('supply the corresponding base report')
            prev=reuse_adaptive.resolve();pr=json.loads((prev/'validation.json').read_text());brdir=reuse_base.resolve()
        br=json.loads((brdir/'validation.json').read_text())
        if pr['status']!='passed_adaptive_reference' or br['status']!='passed_consolidated_reference' or pr['base']['report_sha256']!=digest(brdir/'validation.json'):
            raise ValueError('prior report mismatch')
        for old in (pr,br):
            if not old['source_sha256'] or any(digest(ROOT/p)!=h for p,h in old['source_sha256'].items()):raise ValueError('prior source drift')
        compiled={}
        for p in (*base.DEPENDENCIES,*base.SOURCES,*adaptive.DEPS,adaptive.MODULE):
            rel=p.with_suffix('.olean');src=prev/'olean'/rel;dest=build/rel;dest.parent.mkdir(parents=True,exist_ok=True)
            if p.as_posix() in pr['base']['compiled_sha256'] and digest(src)!=pr['base']['compiled_sha256'][p.as_posix()]:raise ValueError('prior base artifact drift')
            shutil.copyfile(src,dest);compiled[p.as_posix()]=digest(dest)
        report['prior']={'fresh':fresh,'adaptive_report_sha256':digest(prev/'validation.json'),'base_report_sha256':digest(brdir/'validation.json'),'compiled_sha256':compiled};write()
        env=dict(os.environ);env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(build)+(os.pathsep+env['LEAN_PATH'] if direct and env.get('LEAN_PATH') else '')
        cmd=['lean'] if direct else ['lake','env','lean'];flags=['--root='+str(ROOT),'-j','1'];strict=flags+['-DwarningAsError=true']
        version=execute(cmd+['--version'],'toolchain',60).strip()
        if version!=pr['toolchain']['lean']:raise ValueError('Lean version drift')
        mathlib=Path(os.environ['MATHLIB_ROOT']) if direct else ROOT/'.lake/packages/mathlib';packages=mathlib/'.lake/packages' if direct else ROOT/'.lake/packages'
        def rev(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True,timeout=30).strip()
        if rev(mathlib)!=base.MATHLIB_REVISION or {n:rev(packages/n) for n in base.PACKAGE_REVISIONS}!=base.PACKAGE_REVISIONS:raise ValueError('Mathlib revision drift')
        report['toolchain']={'lean':version,'mathlib':base.MATHLIB_REVISION,'packages':base.PACKAGE_REVISIONS,'direct':direct};write()
        for p in (CATEGORY,*SOURCES):
            dest=build/p.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
            execute(cmd+(flags if p==CATEGORY else strict)+['-o',str(dest),p.as_posix()],p.stem)
            if not dest.is_file():raise RuntimeError('missing compiled module')
        execute(cmd+strict+[str(cases.TEST)],'guards');report['passed_cases']=len(rows);write()
        ax=out/'Axioms.lean';ax.write_text('\n'.join('import '+'.'.join(p.with_suffix('').parts) for p in SOURCES)+'\n'+'\n'.join('#print axioms '+base.PREFIX+n for n in names)+'\n')
        report['axioms']=base.axiom_inventory(execute(cmd+strict+[str(ax)],'axioms'),names);report['checked_theorems']=len(names)
        if pre.check(ROOT)!=reg or any(digest(ROOT/p)!=h for p,h in report['source_sha256'].items()):raise ValueError('source drift')
        report['status']='passed_round86_reference'
    except (OSError,ValueError,RuntimeError,KeyError,subprocess.SubprocessError) as e:report['error']=str(e)
    finally:write()
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path,required=True);p.add_argument('--direct',action='store_true');p.add_argument('--reuse-adaptive',type=Path);p.add_argument('--reuse-base',type=Path);a=p.parse_args();r=audit(a.out,a.direct,a.reuse_adaptive,a.reuse_base);print(r['status']);return int(r['status']!='passed_round86_reference')

if __name__=='__main__':raise SystemExit(main())

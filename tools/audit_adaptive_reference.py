"""Audit the bounded integrated adaptive-HMC reference and its dependencies.

Default: fresh base replay then fresh numerical/adaptation dependencies, strict
new-module compilation, generated guards and theorem axiom inventory.
--base-audit reuses a completed local base audit; this is explicitly reported.
Neither path promotes certification gates.
"""
from __future__ import annotations
import argparse
import json
import os
import re
import subprocess
import shutil
from pathlib import Path
from . import audit_consolidated_reference as base
from . import adaptive_reference_cases as fixtures
from .audit_warmup_reference import digest

ROOT=fixtures.ROOT
MODULE=Path('AxiomInferPreRustReference/Adaptive.lean')
DEPS=tuple(Path('AxiomInfer/Numerics')/(name+'.lean') for name in ('Precision','Dyadic','RationalInterval','ExpInterval'))+(Path('AxiomInferWarmupReference/Reference.lean'),)


def audit(out,direct=False,base_audit=None):
    out=out.resolve();out.mkdir(parents=True,exist_ok=False)
    report={'round':85,'status':'incomplete','reference_only':True,'native_l4':0,'ready_for_full_rust':False,'logs':{},'passed_cases':0,'checked_theorems':0,
            'limitations':['One-dimensional Gaussian HMC with supplied addressed momentum and log-uniform tape.',
                           'Exp midpoints have proved absolute error bounds; warmup gains are supplied rationals.',
                           'No continuous random-source law, adaptive checkpoint wire format, general-dimensional metric or IEEE refinement.']}
    target=out/'validation.json'
    def write(): target.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    def execute(argv,name,timeout=600):
        log=out/(name+'.log')
        try:
            with log.open('wb') as f: rc=subprocess.run(argv,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout,check=False).returncode
        except subprocess.TimeoutExpired: rc=124
        report['logs'][name]={'returncode':rc,'sha256':digest(log)};write()
        if rc: raise RuntimeError(f'{name} failed ({rc}); see {log}')
        return log.read_text(encoding='utf-8')
    write()
    try:
        code,data=fixtures.build()
        if fixtures.TEST.read_text()!=code or fixtures.DATA.read_text()!=data: raise ValueError('fixture drift')
        cases=json.loads(data)['cases'];ids=re.findall(r'(?m)^-- (round85-adaptive-\d+):',code)
        if ids!=[x['id'] for x in cases] or len(ids)!=len(set(ids)) or len(ids)!=len(re.findall(r'(?m)^#guard ',code)): raise ValueError('fixture inventory mismatch')
        source=(ROOT/MODULE).read_text();names=base.theorem_names(source)
        if not names or len(names)!=len(set(names)) or re.search(r'\b(sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',source,flags=re.S)): raise ValueError('unexpected theorem declaration or placeholder')
        inputs=[*DEPS,MODULE,fixtures.TEST.relative_to(ROOT),fixtures.DATA.relative_to(ROOT),Path('tools/adaptive_reference_cases.py'),Path('tools/audit_adaptive_reference.py')]
        report['source_sha256']={p.as_posix():digest(ROOT/p) for p in inputs};report['theorem_count']=len(names);report['test_cases']=len(cases);write()
        fresh=base_audit is None
        bdir=(out/'base') if fresh else base_audit.resolve()
        br=base.audit(bdir,direct) if fresh else json.loads((bdir/'validation.json').read_text())
        if br['status']!='passed_consolidated_reference' or not br['source_sha256'] or any(digest(ROOT/p)!=h for p,h in br['source_sha256'].items()): raise ValueError('base source audit mismatch')
        # A supplied audit is local evidence, not authentication of compiled bytes.
        for p in (*base.DEPENDENCIES,*base.SOURCES):
            if not (bdir/'olean'/p.with_suffix('.olean')).is_file(): raise ValueError('missing base compiled module')
        report['base']={'fresh':fresh,'report_sha256':digest(bdir/'validation.json'),'compiled_sha256':{p.as_posix():digest(bdir/'olean'/p.with_suffix('.olean')) for p in (*base.DEPENDENCIES,*base.SOURCES)}};write()
        build=out/'olean';build.mkdir()
        # Lean resolves the root namespace directory before the module name.
        # Merge the audited base closure to avoid shadowing Policy.olean.
        for p in (*base.DEPENDENCIES,*base.SOURCES):
            rel=p.with_suffix('.olean');dest=build/rel;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(bdir/'olean'/rel,dest)
            if digest(dest)!=report['base']['compiled_sha256'][p.as_posix()]: raise ValueError('base compiled bytes changed')
        env=dict(os.environ);env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=os.pathsep.join([str(build)]+([env['LEAN_PATH']] if direct and env.get('LEAN_PATH') else []))
        cmd=['lean'] if direct else ['lake','env','lean'];flags=['--root='+str(ROOT),'-j','1','-DwarningAsError=true']
        version=execute(cmd+['--version'],'toolchain',60)
        if version.strip()!=br['toolchain']['lean']: raise ValueError('Lean version mismatch')
        mathlib=Path(os.environ['MATHLIB_ROOT']) if direct else ROOT/'.lake/packages/mathlib'
        packages=mathlib/'.lake/packages' if direct else ROOT/'.lake/packages'
        def revision(p): return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True,timeout=30).strip()
        if revision(mathlib)!=base.MATHLIB_REVISION or {n:revision(packages/n) for n in base.PACKAGE_REVISIONS}!=base.PACKAGE_REVISIONS: raise ValueError('Mathlib revision mismatch')
        report['toolchain']=br['toolchain'];write()
        for p in (*DEPS,MODULE):
            dest=build/p.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
            execute(cmd+flags+['-o',str(dest),str(ROOT/p)],p.stem)
            if not dest.is_file(): raise RuntimeError('missing compiled module '+str(p))
        execute(cmd+flags+[str(fixtures.TEST)],'guards');report['passed_cases']=len(cases);write()
        ax=out/'Axioms.lean';ax.write_text('import AxiomInferPreRustReference.Adaptive\n'+'\n'.join('#print axioms '+base.PREFIX+n for n in names)+'\n',encoding='utf-8')
        report['axioms']=base.axiom_inventory(execute(cmd+flags+[str(ax)],'axioms'),names);report['checked_theorems']=len(names)
        if any(digest(ROOT/p)!=h for p,h in report['source_sha256'].items()): raise ValueError('source changed during audit')
        report['status']='passed_adaptive_reference'
    except (OSError,ValueError,RuntimeError,KeyError,subprocess.SubprocessError) as exc: report['error']=str(exc)
    finally: write()
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True,type=Path);p.add_argument('--direct',action='store_true');p.add_argument('--base-audit',type=Path);a=p.parse_args()
    r=audit(a.out,a.direct,a.base_audit);print(r['status']);return int(r['status']!='passed_adaptive_reference')

if __name__=='__main__': raise SystemExit(main())

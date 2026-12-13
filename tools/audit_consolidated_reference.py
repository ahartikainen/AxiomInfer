#!/usr/bin/env python3
"""Fresh Lean compile, executable guards and axiom audit for Round 85.

This is scoped consolidated reference evidence. Never changes the core registry,
pre-Rust gate, or native L4. --direct is the pinned offline cache route.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
from pathlib import Path

from . import consolidated_reference_cases as fixtures
from .audit_warmup_reference import (ALLOWED_AXIOMS, LEAN_REVISION,
    MATHLIB_REVISION, PACKAGE_REVISIONS, digest)

ROOT = fixtures.ROOT
SOURCES = tuple(Path('AxiomInferPreRustReference') / (name+'.lean') for name in ('Quadratic','Execution','Policy'))
DEPENDENCIES = (Path('AxiomInferFiniteReference/Bootstrap.lean'),)
PREFIX = 'AxiomInfer.PreRustReference.'


def theorem_names(source):
    return re.findall(r'(?m)^theorem (\w+)\b', source)


def axiom_inventory(text, names):
    results = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        name, raw = match.groups()
        axioms = set(a.strip() for a in raw.split(',')) if raw else set()
        if name in results or not axioms <= ALLOWED_AXIOMS:
            raise ValueError(f'unexpected or duplicate axiom dependency: {name}: {sorted(axioms)}')
        results[name] = sorted(axioms)
    if set(results) != {PREFIX+n for n in names}:
        raise ValueError('incomplete or unexpected axiom inventory')
    return results


def audit(out, direct=False):
    out = out.resolve(); out.mkdir(parents=True, exist_ok=False)
    build = out/'olean'; build.mkdir()
    report = {'round':85,'status':'incomplete','reference_only':True,'native_l4':0,
              'ready_for_full_rust':False,'logs':{},'passed_cases':0,'checked_theorems':0,
              'limitations':['Closed quadratic and finite two-state references; not a general AD or inference provider.',
                  'Slice-tree diagnostic does not establish a NUTS transition law.',
                  'Fixed normal HMC tape, not a continuous source, full warmup integration or authentication.',
                  'No full SoftAbs/RMHMC convergence, general optimization, or native refinement.']}
    target = out/'validation.json'
    def write(): target.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    def execute(argv,name,timeout):
        log = out/(name+'.log')
        try:
            with log.open('wb') as stream:
                rc = subprocess.run(argv,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,
                                    timeout=timeout,check=False).returncode
        except subprocess.TimeoutExpired:
            rc=124
        report['logs'][name]={'returncode':rc,'sha256':digest(log)};write()
        if rc: raise RuntimeError(f'{name} failed ({rc}); see {log}')
        return log.read_text(encoding='utf-8')
    write()
    try:
        code,data=fixtures.build()
        if (ROOT/fixtures.TEST).read_text(encoding='utf-8')!=code or (ROOT/fixtures.DATA).read_text(encoding='utf-8')!=data:
            raise ValueError('fixture drift')
        cases=json.loads(data)['cases']; ids=re.findall(r'(?m)^-- (round85-\d+):',code)
        if ids!=[c['id'] for c in cases] or len(ids)!=len(set(ids)) or len(ids)!=len(re.findall(r'(?m)^#guard ',code)):
            raise ValueError('fixture inventory mismatch')
        source='\n'.join((ROOT/p).read_text(encoding='utf-8') for p in SOURCES); names=theorem_names(source)
        if not names or len(names)!=len(set(names)) or re.search(r'\b(sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',source,flags=re.S)):
            raise ValueError('unexpected theorem declaration or placeholder')
        inputs=[*DEPENDENCIES,*SOURCES,fixtures.TEST,fixtures.DATA,Path('tools/consolidated_reference_cases.py'),Path('tools/audit_consolidated_reference.py'),
                Path('tools/audit_warmup_reference.py'),Path('verification/pre-rust/models.json')]
        report['source_sha256']={p.as_posix():digest(ROOT/p) for p in inputs}
        report['test_cases']=len(cases); report['theorem_count']=len(names);write()
        env=dict(os.environ);env['LEAN_NUM_THREADS']='1'
        env['LEAN_PATH']=str(build)+(os.pathsep+env['LEAN_PATH'] if direct and env.get('LEAN_PATH') else '')
        cmd=['lean'] if direct else ['lake','env','lean']
        version=execute(cmd+['--version'],'toolchain',60)
        if 'version 4.36.0' not in version or LEAN_REVISION not in version: raise ValueError('unexpected Lean version')
        mathlib=Path(os.environ['MATHLIB_ROOT']) if direct else ROOT/'.lake/packages/mathlib'
        def revision(path): return subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True,timeout=30).strip()
        if revision(mathlib)!=MATHLIB_REVISION: raise ValueError('unexpected Mathlib revision')
        package_root=mathlib/'.lake/packages' if direct else ROOT/'.lake/packages'
        packages={name:revision(package_root/name) for name in PACKAGE_REVISIONS}
        if packages!=PACKAGE_REVISIONS: raise ValueError('unexpected Mathlib dependency revisions')
        report['toolchain']={'lean':version.strip(),'mathlib':MATHLIB_REVISION,'packages':packages,'direct':direct};write()
        flags=['--root='+str(ROOT),'-j','1','-DwarningAsError=true']
        for source_path in (*DEPENDENCIES,*SOURCES):
            dest=build/source_path.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
            execute(cmd+flags+['-o',str(dest),str(ROOT/source_path)],source_path.stem,600)
            if not dest.is_file(): raise RuntimeError('missing compiled reference: '+str(source_path))
        execute(cmd+flags+[str(ROOT/fixtures.TEST)],'guards',600)
        report['passed_cases']=len(cases);write()
        ax=out/'Axioms.lean';ax.write_text('import AxiomInferPreRustReference.Policy\n'+'\n'.join('#print axioms '+PREFIX+n for n in names)+'\n',encoding='utf-8')
        log=execute(cmd+['-j','1','-DwarningAsError=true',str(ax)],'axioms',300)
        report['axioms']=axiom_inventory(log,names);report['checked_theorems']=len(names)
        if report['source_sha256']!={p.as_posix():digest(ROOT/p) for p in inputs}: raise ValueError('source changed during audit')
        report['status']='passed_consolidated_reference'
    except (OSError,ValueError,RuntimeError,KeyError,subprocess.SubprocessError) as exc:
        report['error']=str(exc)
    finally: write()
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path,required=True);p.add_argument('--direct',action='store_true');args=p.parse_args()
    r=audit(args.out,args.direct);print(r['status']);return int(r['status']!='passed_consolidated_reference')


if __name__=='__main__': raise SystemExit(main())

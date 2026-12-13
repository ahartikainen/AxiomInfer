#!/usr/bin/env python3
"""Fresh local build, guard and axiom audit of the Round 82 reference extension.

This audit is additive and does not change the pre-Rust or native L4 gate.
The default invocation uses the repository's pinned Lake environment; --direct
is for a separately restored, explicitly verified offline Lean/Mathlib cache.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from . import warmup_reference_cases as fixtures

ROOT = fixtures.ROOT
SOURCE = Path('AxiomInferWarmupReference/Reference.lean')
LEAN_REVISION = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB_REVISION = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
PACKAGE_REVISIONS = {
    'Cli': '50810f72af7618bee62fe9800dc26e806c188703',
    'LeanSearchClient': '4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9',
    'Qq': 'ff055a2fcc835935e0ae607339b455a5f5896b4b',
    'aesop': '66ff77cf0c4c898799e4b94d14db55f7a02d0c5a',
    'batteries': 'b4b25a3886a16daacaf6615c2eea7170a6e8f458',
    'importGraph': '8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0',
    'plausible': '054b228ce0ac61d767c6e71ba73a24728f191b72',
    'proofwidgets': '2f0f3520daeac2d9310ff25b7a877a0e5cdaa203',
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorem_names(source):
    return re.findall(r'(?m)^theorem (\w+)\b', source)


def axiom_inventory(text, names):
    prefix = 'AxiomInfer.WarmupReference.'
    results = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        name, raw = match.groups()
        if name in results:
            raise ValueError(f'duplicate axiom record: {name}')
        axioms = set(a.strip() for a in raw.split(',')) if raw else set()
        if not axioms <= ALLOWED_AXIOMS:
            raise ValueError(f'nonstandard axiom dependency: {name}: {sorted(axioms)}')
        results[name] = sorted(axioms)
    if set(results) != {prefix+n for n in names}:
        raise ValueError('incomplete or unexpected axiom inventory')
    return results


def audit(out, direct=False):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    build = out/'olean'
    build.mkdir()
    report = {'status':'incomplete','reference_only':True,'native_l4':0,
              'ready_for_full_rust':False,'round':82,'groups':{},'logs':{},
              'limitations':['No full repository replay or native certification is implied.',
                  'The transition observations and rational gain table are inputs; no sampler law or real-coefficient error proof is asserted.',
                  'JSON parser round-trip is exercised by fixtures; only the typed checkpoint and rational codec properties are proved.']}
    target = out/'validation.json'
    def write():
        target.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    def execute(argv, name, timeout):
        log = out/(name+'.log')
        try:
            with log.open('wb') as stream:
                rc = subprocess.run(argv,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,
                                    timeout=timeout,check=False).returncode
        except subprocess.TimeoutExpired:
            rc=124
        report['logs'][name]={'returncode':rc,'sha256':digest(log)}
        write()
        if rc:
            raise RuntimeError(f'{name} failed ({rc}); see {log}')
        return log.read_text(encoding='utf-8')
    write()
    try:
        expected_code, expected_data = fixtures.build()
        if (ROOT/fixtures.TEST).read_text(encoding='utf-8') != expected_code or (ROOT/fixtures.DATA).read_text(encoding='utf-8') != expected_data:
            raise ValueError('fixture drift; regenerate only after reviewing changes')
        cases=json.loads(expected_data)['cases']
        ids=re.findall(r'(?m)^-- (warmup-\d+):', expected_code)
        if ids!=[c['id'] for c in cases] or len(ids)!=len(set(ids)) or len(ids)!=len(re.findall(r'(?m)^#guard ',expected_code)):
            raise ValueError('fixture ID/guard mismatch')
        names=theorem_names((ROOT/SOURCE).read_text(encoding='utf-8'))
        if not names or len(names)!=len(set(names)):
            raise ValueError('empty or duplicate theorem inventory')
        inputs=(SOURCE,fixtures.TEST,fixtures.DATA,Path('tools/warmup_reference_cases.py'),Path('tools/audit_warmup_reference.py'))
        report['source_sha256']={p.as_posix():digest(ROOT/p) for p in inputs}
        report['test_cases']=len(cases)
        report['theorem_count']=len(names)
        report['passed_cases']=0
        report['checked_theorems']=0
        write()
        env=dict(os.environ)
        env['LEAN_NUM_THREADS']='1'
        env['LEAN_PATH']=str(build)+(os.pathsep+env['LEAN_PATH'] if direct and env.get('LEAN_PATH') else '')
        cmd=['lean'] if direct else ['lake','env','lean']
        version=execute(cmd+['--version'],'toolchain',60)
        if 'version 4.36.0' not in version or LEAN_REVISION not in version:
            raise ValueError('unexpected Lean version or revision')
        mathlib=Path(os.environ['MATHLIB_ROOT']) if direct else ROOT/'.lake/packages/mathlib'
        def revision(path):
            return subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True,timeout=30).strip()
        if revision(mathlib)!=MATHLIB_REVISION:
            raise ValueError('unexpected Mathlib revision')
        package_root=mathlib/'.lake/packages' if direct else ROOT/'.lake/packages'
        packages={name:revision(package_root/name) for name in PACKAGE_REVISIONS}
        if packages!=PACKAGE_REVISIONS:
            raise ValueError('unexpected Mathlib dependency revisions')
        report['toolchain']={'lean':version.strip(),'mathlib':MATHLIB_REVISION,'packages':packages,'direct':direct}
        write()
        flags=['--root='+str(ROOT),'-j','1','-DwarningAsError=true']
        olean=build/SOURCE.with_suffix('.olean'); olean.parent.mkdir(parents=True)
        execute(cmd+flags+['-o',str(olean),str(ROOT/SOURCE)],'reference',600)
        if not olean.is_file():
            raise RuntimeError('missing compiled reference')
        execute(cmd+flags+[str(ROOT/fixtures.TEST)],'guards',600)
        report['passed_cases']=len(cases)
        report['groups']['warmup']={'status':'passed','count':len(cases)}
        write()
        ax=out/'Axioms.lean'
        ax.write_text('import AxiomInferWarmupReference.Reference\n'+'\n'.join('#print axioms AxiomInfer.WarmupReference.'+n for n in names)+'\n',encoding='utf-8')
        log=execute(cmd+['-j','1','-DwarningAsError=true',str(ax)],'axioms',300)
        report['axioms']=axiom_inventory(log,names)
        report['checked_theorems']=len(names)
        if report['source_sha256']!={p.as_posix():digest(ROOT/p) for p in inputs}:
            raise ValueError('source changed during audit')
        report['status']='passed_reference_extension'
    except (OSError,ValueError,RuntimeError,KeyError,subprocess.SubprocessError) as exc:
        report['error']=str(exc)
    finally:
        write()
    return report


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--direct',action='store_true',help='Use verified offline cache instead of Lake')
    args=parser.parse_args()
    report=audit(args.out,args.direct)
    print(report['status'])
    return int(report['status']!='passed_reference_extension')


if __name__=='__main__':
    sys.exit(main())

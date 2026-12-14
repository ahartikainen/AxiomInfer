"""Build and validate the native candidate, not an L4 certificate.

Release MIR text is unstable. Accept only the complete reviewed arithmetic
function bodies with the exact compiler pin. This is a conservative host-side
matcher, not a verified parser, compiler, or Rust/MIR semantics proof.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import native_foundation_cases as fixtures
from . import l4_native_plan as plan

ROOT=plan.ROOT
VERSION='1.100.1'
REVISION='20ddd01716a87c0fcf06ae4752d85a4abc15bcdf'
TARGET='x86_64-unknown-linux-gnu'
TEMPLATE=Path('verification/round93/checked-mir-template.txt')
INPUTS=(plan.PLAN,plan.FOUNDATION,plan.RUST_SOURCE,fixtures.TEST,fixtures.DATA,fixtures.TSV,TEMPLATE,
        Path('native/Cargo.toml'),Path('native/Cargo.lock'),Path('native/tests/conformance.rs'),
        Path('tools/native_foundation_cases.py'),Path('tools/l4_native_plan.py'),Path('tools/native_foundation_audit.py'))


def check_fixtures(root=ROOT):
    for p,s in zip((fixtures.TEST,fixtures.DATA,fixtures.TSV),fixtures.render(),strict=True):
        if (root/p).read_text(encoding='utf-8')!=s:
            raise ValueError('native fixture drift: '+str(p))
    return len(json.loads((root/fixtures.DATA).read_text())['cases'])


def mir_inventory(text, root=ROOT):
    found={}
    template=(root/TEMPLATE).read_text(encoding='utf-8')
    for name in plan.FUNCTIONS:
        matches=re.findall(r'(?ms)^fn '+re.escape(name)+r'\(.*?^}',text)
        if len(matches)!=1:
            raise ValueError('missing or duplicate MIR body: '+name)
        body=matches[0]
        status='inventory_only'
        if name in ('add64','sub64','mul64'):
            op=name[:-2]
            expected=template.replace('@FUNCTION@',name).replace('@OP@',op).replace('@INSTRUCTION@',op.capitalize())
            # Preserve token spelling and token order; ignore only whitespace.
            if body.split()!=expected.split():
                raise ValueError('unreviewed checked-integer MIR body: '+name)
            status='exact_template_match'
        found[name]={'status':status,'body_sha256':__import__('hashlib').sha256(body.encode()).hexdigest()}
    return found


def check_version(text):
    if not all(x in text.splitlines() for x in (f'release: {VERSION}',f'commit-hash: {REVISION}',f'host: {TARGET}')):
        raise ValueError('unexpected rustc pin or host')


def audit(out):
    out=out.resolve();out.mkdir(parents=True,exist_ok=False)
    report={'schema_version':1,'status':'incomplete','native_l4':0,'reference_only_claims':True,
            'identity':{'commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
                        'run_id':os.environ.get('GITHUB_RUN_ID','local'),'attempt':int(os.environ.get('GITHUB_RUN_ATTEMPT','1'))},
            'source_sha256':{str(p):plan.digest(ROOT/p) for p in INPUTS},'processes':{},
            'limitations':['MIR text matcher and Rust compiler/lowering are trusted; no independently verified extraction or machine-code refinement.',
                           'Only three checked-integer bodies have a matched template; remaining native functions have reference proofs and tests, not extracted-code proofs.',
                           'No inference backend, FFI, IEEE floating point, PRNG or L4 scope is certified.']}
    def save():
        (out/'native-report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    save()
    try:
        if os.environ.get('GITHUB_SHA',report['identity']['commit'])!=report['identity']['commit']:
            raise ValueError('native source commit mismatch')
        if subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=ROOT,text=True).strip():
            raise ValueError('native source checkout has tracked modifications')
        plan.check(); n=check_fixtures();report['vectors']=n
        env={k:v for k,v in os.environ.items() if not (k.startswith('RUSTFLAGS') or k.startswith('RUSTC_') or k.startswith('CARGO_'))}
        env.pop('RUSTC',None);env.pop('RUSTDOC',None);env.pop('RUSTDOCFLAGS',None)
        with tempfile.TemporaryDirectory(prefix='axiominfer-native-') as tmp:
            target=Path(tmp)/'target';env['CARGO_TARGET_DIR']=str(target)
            env['CARGO_HOME']=str(Path(tmp)/'cargo-home')
            def run(name,argv):
                log=out/(name+'.log')
                try:
                    with log.open('wb') as stream:
                        rc=subprocess.run(argv,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=300,check=False).returncode
                except subprocess.TimeoutExpired: rc=124
                report['processes'][name]={'argv':argv,'returncode':rc,'log_sha256':plan.digest(log)};save()
                if rc:raise ValueError(f'{name} failed: {rc}')
                return log.read_text(encoding='utf-8')
            check_version(run('rustc',['rustc','-Vv']))
            run('cargo',['cargo','-V'])
            cargo=['cargo']; manifest=['--manifest-path','native/Cargo.toml']
            run('fmt',cargo+['fmt']+manifest+['--','--check'])
            for name,flags in [('debug',[]),('release',['--release'])]:
                log=run(name,cargo+['test']+manifest+['--offline','--locked',*flags,'--','--nocapture'])
                if f'Verified {n} frozen cross-language vectors' not in log:
                    raise ValueError('native test vector coverage missing')
            run('clippy',cargo+['clippy']+manifest+['--offline','--locked','--all-targets','--','-D','warnings'])
            run('mir',cargo+['rustc']+manifest+['--offline','--locked','--release','--lib','--','--emit=mir'])
            mirs=list(target.rglob('axiominfer_native*.mir'))
            if len(mirs)!=1: raise ValueError('unexpected release MIR inventory')
            shutil.copyfile(mirs[0],out/'native.mir')
            report['mir_sha256']=plan.digest(out/'native.mir')
            report['functions']=mir_inventory((out/'native.mir').read_text(encoding='utf-8'))
        if report['source_sha256']!={str(p):plan.digest(ROOT/p) for p in INPUTS}:
            raise ValueError('native audit inputs changed')
        report['status']='passed_candidate_audit'
    except (OSError,ValueError,KeyError,subprocess.SubprocessError) as e:
        report['error']=str(e)
    finally: save()
    print(json.dumps(report,sort_keys=True));return report


def verify(out,current):
    plan.check()
    r=json.loads((out/'native-report.json').read_text(encoding='utf-8'))
    if (r['schema_version']!=1 or r['reference_only_claims'] is not True or r['identity']!=current or r['status']!='passed_candidate_audit' or r['native_l4']!=0
        or r['source_sha256']!={str(p):plan.digest(ROOT/p) for p in INPUTS} or r['vectors']!=check_fixtures()):
        raise ValueError('native candidate report mismatch')
    if set(r['processes'])!={'rustc','cargo','fmt','debug','release','clippy','mir'}:
        raise ValueError('native process inventory mismatch')
    for name,p in r['processes'].items():
        if p['returncode']!=0 or p['log_sha256']!=plan.digest(out/(name+'.log')):
            raise ValueError('native log mismatch: '+name)
    check_version((out/'rustc.log').read_text(encoding='utf-8'))
    for name in ('debug','release'):
        if f"Verified {r['vectors']} frozen cross-language vectors" not in (out/(name+'.log')).read_text(encoding='utf-8'):
            raise ValueError('native case count mismatch: '+name)
    if r['mir_sha256']!=plan.digest(out/'native.mir') or r['functions']!=mir_inventory((out/'native.mir').read_text(encoding='utf-8')):
        raise ValueError('native MIR evidence mismatch')
    return {'status':r['status'],'vectors':r['vectors'],'functions':len(r['functions']),
            'template_matches':sum(v['status']=='exact_template_match' for v in r['functions'].values()),'native_l4':0}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True,type=Path);a=p.parse_args()
    return int(audit(a.out)['status']!='passed_candidate_audit')

if __name__=='__main__':raise SystemExit(main())

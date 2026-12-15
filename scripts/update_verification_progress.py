#!/usr/bin/env python3
"""Generate AxiomInfer's AxiomAD-style verification atlas from reviewed registries.

This is a read-only visualization of maturity and audit evidence, not a certifier.
Run from any directory. --record-run reads a successful development audit via gh.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
from html import escape
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import audit_pre_rust, hosted_pre_rust as hosted, incremental_pre_rust as incremental
from tools import manage_development_artifacts as artifacts
from tools import collect_development_evidence as collector
from tools import l4_native_plan
from tools.verify_proof_artifact import gh_download

REPO = 'ahartikainen/AxiomInfer'
LEDGER = 'research/progress/campaign-evidence.json'
TEMPLATE = 'research/progress/dashboard.html.in'
SVG = 'docs/verification-progress.svg'
HTML = 'docs/verification-progress.html'
BEGIN = '<!-- verification-progress:begin -->'
END = '<!-- verification-progress:end -->'
# Exactly the same maturity colors as AxiomAD's verification atlas.
PALETTE = {'L0':'#a5b0bf','L1':'#e5a13b','L2':'#9869d5','L3':'#4685cf',
           'L4':'#26985b','L5':'#0d9488','L6':'#176a63','unknown':'#d9e0e8'}
LEVELS = {'L0':'Specification', 'L1':'Checked mathematics',
          'L2':'Executable Lean refinement', 'L3':'Scoped numerical correctness',
          'L4':'Native refinement', 'L5':'Reserved: verified optimization',
          'L6':'Reserved: integrated benchmarks', 'unknown':'Unassessed / open'}
GROUPS = {'probability':'Probability / MH', 'hmc':'HMC', 'nuts':'NUTS',
          'rmhmc':'SoftAbs RMHMC', 'optimization':'Optimization', 'vi':'Variational inference',
          'smc':'SMC / filtering', 'ad':'AxiomAD integration', 'rng':'Random source',
          'execution':'Execution / backends', 'numerics':'Numerical foundations',
          'native-bridge':'Native refinement', 'validation':'Validation / benchmarks'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def raw(path):
    p = Path(path)
    require(not p.is_absolute() and '..' not in p.parts, f'unsafe path: {path}')
    return (ROOT / p).read_bytes()


def load(path):
    return json.loads(raw(path))


def indexed(rows, key='id'):
    out = {}
    for r in rows:
        k = r[key]
        require(isinstance(k, str) and k and k not in out, f'duplicate or invalid {key}: {k}')
        out[k] = r
    return out


def entry(ident, group, title=None, level=None, status='Unassessed', evidence='none', **fields):
    require(level is None or level in LEVELS, f'unknown level: {level}')
    return dict(id=ident, title=title or ident, group=group, level=level, status=status,
                evidence=evidence, **fields)


def plans():
    registry = audit_pre_rust.check(ROOT)
    return {s: hosted.make_plan(s, registry) for s in hosted.SUITES}


def plan_hash(plan):
    # Full source-bound snapshot; independent of Python AST dump versions.
    # A new suite may change shared runner bytes, so this display is conservative
    # until the next successful incremental hosted audit records a fresh snapshot.
    return sha(incremental.canonical(plan))


def case_ids(plan):
    return sorted(c for shard in plan['shards'] for c in shard['case_ids'])


def record_archive(archive, identity, metadata, contexts):
    """Inspect authenticated, successful run artifact; preserve only a reviewed summary.

    Callers establish GitHub run success, artifact ID, repository and digest.
    The hosted gate independently validates provenance; we also verify ZIP
    inventory, receipts, exact guard/theorem lists and current suite fingerprints.
    """
    archive = Path(archive)
    with archive.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    require(metadata['digest'] == 'sha256:' + digest, 'artifact digest mismatch')
    require(metadata['name'] == artifacts.combined_name(identity), 'artifact name mismatch')
    require(re.fullmatch(r'[0-9a-f]{40}', identity['commit']) and identity['run_id'].isdecimal(), 'invalid run identity')
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work) / 'bundle'
        artifacts.extract_checked(archive, folder)
        bundle = artifacts.verify_bundle(folder, identity)
        require(bundle['status'] == 'passed' and all(v == 'success' for v in bundle['workflow_jobs'].values()), 'incomplete hosted audit')
        require(set(bundle['results']) == {'pre_rust','provider','regression'} and all(v['status']=='passed' for v in bundle['results'].values()), 'incomplete bundle results')
        summary = json.loads((folder/'pre-rust-summary/summary.json').read_text())
        require(summary['identity']==identity and summary['status']=='passed' and summary['native_l4']==0, 'summary identity/status mismatch')
        require(set(summary['suites']) == set(contexts), 'audit suite inventory differs from checkout')
        suites = {}
        for name, context in contexts.items():
            plan, texts, axiom_source = context
            row = summary['suites'][name]
            directory = folder/'pre-rust-receipts'/f"AxiomInfer-pre-rust-{identity['run_id']}-{name}"
            report = json.loads((directory/'report.json').read_text())
            origin = report['identity']
            fp = plan_hash(plan)
            if row['execution'] == 'reused':
                side = json.loads((directory/'reuse.json').read_text())
                hosted_fp = side['fingerprint']
                require(re.fullmatch(r'[0-9a-f]{64}', hosted_fp), 'invalid hosted fingerprint')
                incremental.validate_sidecar(side, identity, origin, hosted_fp, directory)
                require(row['origin']==origin and row['fingerprint']==hosted_fp, 'reuse summary mismatch')
                # The successful hosted collector independently checked the original
                # commit and source bundle. Check its complete guard/axiom logs again.
                historical_plan = report['plan']
                ignored = {incremental.DRIVER_PATH, incremental.WORKFLOW_PATH, *incremental.REVIEW_ONLY}
                def comparable(p):
                    return {**p, 'source_sha256': {k:v for k,v in p['source_sha256'].items() if k not in ignored}}
                require(comparable(historical_plan)==comparable(plan), 'historical suite definition differs')
            else:
                hosted_fp = None
                require(row['execution']=='fresh' and origin['commit']==identity['commit'] and origin['run_id']==identity['run_id'], 'invalid fresh receipt')
                require(report['plan']==plan, 'fresh plan differs from checkout')
                historical_plan = plan
            verified = hosted.verify_report_context(name, directory, origin, (historical_plan, texts, axiom_source))
            ids, names = case_ids(plan), sorted(plan['theorems'])
            require(verified['status']=='passed' and verified['passed_ids']==ids and verified['checked_names']==names, 'incomplete suite receipt')
            require(row['status']=='passed' and row['passed_ids']==ids and row['checked_names']==names and row['cases']==len(ids) and row['theorems']==len(names), 'summary differs from receipt')
            suites[name] = dict(fingerprint=fp, hosted_fingerprint=hosted_fp, origin=origin, execution=row['execution'],
                                case_ids=ids, theorems=names, report_sha256=sha((directory/'report.json').read_bytes()))
        total_cases = sum(len(r['case_ids']) for r in suites.values())
        total_names = sum(len(r['theorems']) for r in suites.values())
        require(total_cases == summary['registered_passed']+summary['reference_passed'] == summary['registered_cases']+summary['reference_cases'], 'guard count mismatch')
        require(total_names == summary['checked_theorems']==summary['reference_theorems'], 'theorem count mismatch')
        native = collector.verify_regression(folder/'regression-receipts', identity)
        provider = collector.verify_provider(folder/'provider-receipts', identity)
        require(native==bundle['results']['regression'] and provider==bundle['results']['provider'], 'regression or provider receipt differs from bundle')
        mir = native.get('mir_bridge', {})
        native_dir = folder/'regression-receipts'/native['artifact']/'native'
        native_report = json.loads((native_dir/'native-report.json').read_text())
        bridge_report = json.loads((native_dir/'mir-bridge-report.json').read_text())
        native_hashes = {**native_report['source_sha256'],
                         'verification/round96/reviewed-native.mir':bridge_report['reviewed_mir_sha256'],
                         'tools/native_mir_bridge.py':bridge_report['bridge_source_sha256']}
        return dict(identity=identity, artifact_id=metadata['id'], artifact_sha256=digest,
                    completed=metadata['completed'], mode=summary['audit_mode'], files=len(bundle['files']),
                    suites=suites, guards=total_cases, theorem_audits=total_names,
                    reused_guards=summary['reused_cases'], reused_theorems=summary['reused_theorems'],
                    provider=bundle['results']['provider'], regression=native,
                    native_source_hashes=native_hashes,
                    mir_matches=mir.get('template_matches',0))


def gh_json(endpoint):
    return json.loads(subprocess.check_output(['gh','api',endpoint], cwd=ROOT, timeout=120))


def record_run(run_id, contexts):
    require(run_id.isdecimal(), 'run ID must be numeric')
    run = gh_json(f'repos/{REPO}/actions/runs/{run_id}')
    require(str(run['id'])==run_id and run['status']=='completed' and run['conclusion']=='success'
            and run['path'].split('@')[0]=='.github/workflows/development-audit.yml'
            and run['repository']['full_name']==REPO and run['head_repository']['full_name']==REPO
            and run['head_branch']=='main', 'expected successful main-branch development audit from this repository')
    identity = dict(run_id=run_id, attempt=run['run_attempt'], commit=run['head_sha'])
    # Do not record evidence from an unrelated checkout. A later documentation
    # commit is allowed if the suite fingerprints are still identical.
    subprocess.run(['git','merge-base','--is-ancestor',identity['commit'],'HEAD'], cwd=ROOT, check=True, timeout=30)
    inputs = {k:v for plan,_,_ in contexts.values() for k,v in plan['source_sha256'].items()}
    for path, digest in inputs.items():
        require(sha(subprocess.check_output(['git','show',f"{identity['commit']}:{path}"], cwd=ROOT, timeout=30))==digest, 'audited source differs: '+path)
    name = artifacts.combined_name(identity)
    rows = gh_json(f'repos/{REPO}/actions/runs/{run_id}/artifacts?per_page=100&name={name}')['artifacts']
    rows = [r for r in rows if r['name']==name and not r['expired']]
    require(len(rows)==1 and rows[0]['workflow_run']['head_sha']==identity['commit'] and str(rows[0]['workflow_run']['id'])==run_id, 'missing or ambiguous exact artifact')
    metadata = {**rows[0], 'completed':run['updated_at']}
    with tempfile.TemporaryDirectory() as tmp:
        archive = Path(tmp)/'evidence.zip'
        gh_download(REPO, metadata['id'], archive)
        return record_archive(archive, identity, metadata, contexts)


def build(contexts=None):
    contexts = plans() if contexts is None else contexts
    sources = {}
    def read(path):
        b = raw(path); sources[path] = sha(b); return json.loads(b)
    lev = read('verification/levels.json')
    coverage = read('verification/l4-coverage.json')
    obligations = indexed(read('verification/obligations.json')['obligations'])
    snapshot = read('verification/round95/l4-status.json')
    # Canonical registries, not the historical Round 95 worklist, supply levels
    # and gate state. A future real native verifier must update the policy too.
    require(not lev['native_l4'] and all(r['level'] in ('L0','L1','L2','L3') for r in lev['components']), 'native certification schema changed; update atlas with the native verifier before displaying green')
    scopes = indexed(lev['components']); cats = indexed(coverage['components']); ocats = indexed(coverage['obligations'])
    require(scopes.keys()==cats.keys() and obligations.keys()==ocats.keys(), 'scope/obligation inventories disagree')
    oldgates = indexed(snapshot['gate_tasks']); oldobs = indexed(snapshot['major_obligations'])
    gates = {f'{sid}:{g}' for sid,r in cats.items() for g in r['gate_status']}
    require(oldgates.keys() <= gates and oldobs.keys() <= obligations.keys(), 'historical IDs disappeared; review migration')
    ledger = read(LEDGER)
    require(ledger['repository']==REPO and ledger['schema_version']==1, 'evidence ledger schema mismatch')
    runs = ledger['runs']; run_ids = {(r['identity']['run_id'],r['identity']['attempt']) for r in runs}
    require(len(run_ids)==len(runs), 'duplicate recorded run')
    current = {}; suite_rows=[]; guard_rows=[]; audit_rows=[]
    for name,(plan,_,_) in contexts.items():
        fp=plan_hash(plan); ids=case_ids(plan); names=sorted(plan['theorems'])
        matching = [(r,s) for r in runs if (s:=r['suites'].get(name)) and s['fingerprint']==fp]
        latest = next(((r,r['suites'][name]) for r in reversed(runs) if name in r['suites']), None)
        match = matching[-1] if matching else None
        if match:
            r,s=match
            require(s['case_ids']==ids and s['theorems']==names, 'recorded suite inventory mismatch')
            current[name]=(r,s)
        status = 'Reviewed pass — matching fingerprint' if match else ('Changed; historical evidence only' if latest else 'Awaiting audit')
        ev = 'campaign' if match else 'historical' if latest else 'none'
        info = dict(fingerprint=fp, sources=[plan['fixture'],*[d['path'] for d in plan['dependencies']]],
                    theorems=names, run=match[0]['identity']['run_id'] if match else None,
                    origin=match[1]['origin'] if match else latest[1]['origin'] if latest else None)
        suite_rows.append(entry(name,'Hosted development audit',status=status,evidence=ev,
                                description=f'{len(ids):,} guards; {len(names):,} theorem audits',**info))
        for c in ids:
            guard_rows.append(entry(c,name,status=status,evidence=ev,depends_on=[name],sources=[plan['fixture']]))
        for t in names:
            audit_rows.append(entry(t,name,status=status,evidence=ev,depends_on=[name],sources=[plan['fixture']]))
    maturity=[]; gate_rows=[]
    for sid,s in scopes.items():
        cat=cats[sid]; g=cat['group']; gs=cat['gate_status']; group=GROUPS.get(g,g)
        require(s['level']==cat['baseline_level'] and set(gs)==set(coverage['gates'])==set(cat['required_gates']),f'gate/level mismatch: {sid}')
        require(all(v=='open' for v in gs.values()) and cat['native_evidence'] is None, 'native gate closure requires updated verification policy')
        maturity.append(entry(sid,group,level=s['level'],status='Registered scoped reference; native L4 open',evidence='registered',description=s['scope'],remaining=s['limits'],theorems=s['required_theorems'],sources=cat['reference_sources'],depends_on=[f'{sid}:{gate}' for gate in gs]))
        for gate,state in gs.items():
            key=f'{sid}:{gate}'; old=oldgates.get(key,{})
            group_req=coverage['groups'][g]
            requirement=old.get('requirement') or group_req.get({'reference-completeness':'reference','numerical-completeness':'numeric'}.get(gate,'native'))
            gate_rows.append(entry(key,group,status=state,evidence='historical' if old.get('related_obligation_reviews') else 'none',parent=sid,
                                   description=coverage['gates'][gate],remaining=requirement,gate=gate,
                                   sources=cat['reference_sources'],depends_on=old.get('depends_on',[])+old.get('obligations',[]),
                                   supporting_proofs=old.get('related_obligation_reviews',[])))
    obs=[]
    for ident,r in obligations.items():
        old=oldobs.get(ident,{}); links=old.get('round95_candidate_theorems',[])
        obs.append(entry(ident,GROUPS.get(ocats[ident]['group'],ocats[ident]['group']),status=ocats[ident]['work_status'],
                         evidence='historical' if links or r.get('proved_subclaims') else 'none',description=r['goal'],
                         remaining=old.get('round95_remaining',old.get('next_work','Review remaining contract')),theorems=sorted(set(r.get('proved_subclaims',[])+links)),depends_on=r.get('depends',[]),sources=['verification/obligations.json','verification/round95/l4-status.json']))
    deferred=indexed(read('verification/pre-rust/deferred-cases.json')['cases']); reviews=indexed(read('verification/pre-rust/acceptance-review.json')['cases'])
    require(deferred.keys()==reviews.keys(), 'acceptance inventory mismatch')
    accepts=[]
    for i,r in deferred.items():
        review=reviews[i]; links=review.get('evidence',[])
        accepts.append(entry(i,r['suite'],status=r['status'],evidence='historical' if links else 'none',description=r['expected'],remaining=review['remaining'],supporting_proofs=[f"{l['suite']}: {', '.join(l['case_ids'])}" for l in links],theorems=[t for l in links for t in l.get('theorems',[])],sources=['verification/pre-rust/deferred-cases.json','verification/pre-rust/acceptance-review.json']))
    # Read native candidates from their source-bound worklist; show matching MIR
    # evidence separately. A candidate is not assigned a maturity level.
    native=[]
    native_doc=read('verification/round93/l4-worklist.json')
    native_rows=indexed(native_doc['native_functions'],'function')
    require(native_rows.keys()==l4_native_plan.FUNCTIONS.keys(), 'native inventory changed; update the worklist')
    prior_native=indexed(snapshot['native_functions'],'function')
    latest=runs[-1] if runs else None
    matching_mir=bool(latest and latest['mir_matches'] and 'round96-mir-bridge' in current and all(sha(raw(p))==h for p,h in latest['native_source_hashes'].items()))
    for n,r in native_rows.items():
        ev='campaign' if matching_mir and sha(raw(r['source']))==r['source_sha256'] else 'historical'
        prior=prior_native.get(n,{})
        status='Reviewed MIR match; refinement open' if ev=='campaign' else r['status']
        links=r['reference_theorems']+prior.get('round95_handwritten_model_theorems',[])
        native_sources=[r['source'],r['reference_source']]
        remaining=prior.get('remaining','Independently checked extraction and native refinement remain open.')
        dependencies=r['obligations']+r['scopes']
        if n in ('add64','sub64','mul64') and 'round98-checked-mir' in contexts:
            op=n[:-2]; suite='round98-checked-mir'; plan=contexts[suite][0]
            checked_links=[t for t in plan['theorems'] if t.rsplit('.',1)[-1] in (op+'_decoded',op+'_lines_refine',op+'_text_refines','accepted_no_trap','accepted_overflow_iff','accepted_result_exact')]
            require(len(checked_links)==6,'signed MIR checker theorem inventory changed')
            links=links+checked_links
            native_sources=native_sources+[d['path'] for d in plan['dependencies']]
            dependencies=dependencies+[suite]
            status='Checked MIR decoder pass; native refinement open' if suite in current and matching_mir else 'Checked MIR decoder staged; matching audit pending'
            remaining='Restricted textual decoder and Lean operational semantics; raw normalization tested separately. Compiler, text fidelity, Rust primitive semantics and ABI/code generation remain trusted.'
        word_ops={'bounded_rank':'rank','encode_address':'encode','decode_address':'decode'}
        if n in word_ops and 'round99-word-mir' in contexts:
            op=word_ops[n]; suite='round99-word-mir'; plan=contexts[suite][0]
            checked_links=[t for t in plan['theorems'] if t.rsplit('.',1)[-1] in (op+'_decoded',op+'_graph_exec',op+'_lines_refine',op+'_text_refines','accepted_'+op+'_refines')]
            require(len(checked_links)==5,'word MIR checker theorem inventory changed')
            links=links+checked_links
            native_sources=native_sources+[d['path'] for d in plan['dependencies']]
            dependencies=dependencies+[suite]
            status='Checked word MIR decoder pass; native refinement open' if suite in current and matching_mir else 'Checked word MIR decoder staged; matching audit pending'
            remaining='Restricted reviewed instruction mapping and Lean word execution. Storage markers retained but memory/lifetime and move semantics not certified; compiler, raw normalization and ABI remain trusted/tested boundaries.'
        native.append(entry(n,'CPU serial candidate primitives',status=status,evidence=ev,description=r['reference'],remaining=remaining,theorems=links,depends_on=dependencies,sources=native_sources))
    core=[]
    for t,r in indexed(read('verification/proofs.json')['theorems'],'theorem').items():
        core.append(entry(t,r['source'].split('/')[1] if '/' in r['source'] else 'Core',status='Registered theorem; separate core audit',evidence='registered',sources=[r['source']],description='Source inventory, not a new successful replay. See the core CI audit.'))
    integrated=read('verification/integrated-proofs.json'); receipt=read('verification/integrated-audit-receipt.json')
    joint_ok=receipt['registry_sha256']==sources['verification/integrated-proofs.json']
    bank_doc=read('research/proof-batches/bank.json'); pointer=raw('research/proof-batches/current.txt').decode().strip();sources['research/proof-batches/current.txt']=sha(raw('research/proof-batches/current.txt'))
    active=read(pointer); state_path=active.get('state_path','research/proof-batches/l4-bank-progress-07.json'); state=read(state_path)['proved']
    integrated_by_id=indexed(integrated['modules']); bank_rows=[]
    # Include every bank target; retain historical winner status, and mark new
    # or unreviewed definitions as pending rather than promoting anything.
    for i,r in indexed(bank_doc['problems']).items():
        m=integrated_by_id.get(i); proved=state.get(i); valid=bool(m and proved and m['fingerprint']==proved['fingerprint'] and joint_ok and sha(raw(m['path']))==m['integrated_sha256'])
        bank_rows.append(entry(i,GROUPS.get(r['group'],r['group']),status='Historical joint kernel audit' if valid else 'Historical candidate evidence' if proved else 'Awaiting proof',evidence='historical' if proved or m else 'none',theorems=r['theorems'],depends_on=r.get('depends_on',[]),sources=[r['template']]+([m['path']] if m else [])))
    # Provider registries and their retained receipt are independent inventories.
    provider=[]
    for p in sorted((ROOT/'verification').glob('*contracts.json')):
        rel=p.relative_to(ROOT).as_posix(); doc=read(rel); receipt_path=rel.replace('-contracts.json','-audit-receipt.json'); retained=(ROOT/receipt_path).is_file()
        if retained: read(receipt_path)
        for m in doc.get('modules',[]):
            for t in m['theorems']:
                provider.append(entry(t,p.stem,status='Registered provider theorem; retained audit available' if retained else 'Registered provider theorem; separate hosted audit',evidence='historical' if retained else 'registered',sources=[m['path'],rel]+([receipt_path] if retained else [])))
    campaign=[]
    campaign_doc=read('verification/l4-campaign.json')
    for module in campaign_doc['modules']:
        for t in module['theorems']:
            campaign.append(entry(t,'Earlier L4 reference campaign',status='Registered reference theorem; native L4 open',evidence='registered',sources=[module['path'],'verification/l4-campaign.json']))
    aad=[]
    for r in read('verification/axiomad-reuse.json')['capabilities']:
        aad.append(entry(r['id'],'AxiomAD reuse candidates',status='Unbound dependency contract',description=r['required_adapter_work'],depends_on=r['obligations'],sources=['verification/axiomad-reuse.json']))
    views=[('maturity','Registered maturity',maturity),('gates','Closure gates',gate_rows),('obligations','Major obligations',obs),('acceptance','Acceptance cases',accepts),('native','Native functions',native),('suites','Hosted suites',suite_rows),('audits','Hosted theorem audits',audit_rows),('guards','Executable guards',guard_rows),('core','Core theorem inventory',core),('bank','Proof bank / integrated',bank_rows),('provider','Provider theorems',provider),('reference','Reference campaign',campaign),('aad','AxiomAD dependencies',aad)]
    counts=dict(scopes=len(scopes),l4=0,open_gates=len(gate_rows),major_obligations=len(obs),acceptance=len(accepts),native=len(native),mir_matches=latest['mir_matches'] if matching_mir else 0,
                reviewed_guards=latest['guards'] if latest else 0,reviewed_audits=latest['theorem_audits'] if latest else 0,reviewed_mir_matches=latest['mir_matches'] if latest else 0,reviewed_suites=len(latest['suites']) if latest else 0,
                suite_count=len(suite_rows),matching_suites=len(current),guards=len(guard_rows),passed_guards=sum(len(s['case_ids']) for _,s in current.values()),theorem_audits=len(audit_rows),passed_audits=sum(len(s['theorems']) for _,s in current.values()),core=len(core),bank=len(bank_rows),provider=len(provider),reference_campaign=len(campaign))
    return dict(repository=REPO,palette=PALETTE,level_definitions=LEVELS,counts=counts,levels=dict(Counter(r['level'] for r in maturity)),views=[dict(id=i,name=n,items=rows) for i,n,rows in views],
                runs=[{k:v for k,v in r.items() if k not in ('suites','native_source_hashes','provider','regression')} for r in runs],sources=sources)


def make_svg(data):
    """Script-free GitHub-safe dot atlas, grouped as in AxiomAD."""
    c=data['counts']; v={r['id']:r['items'] for r in data['views']}; out=[]; y=24
    def rect(x,y,w,h,fill='#ffffff',stroke='#e1e7ef',rx=10):
        out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}" stroke="{stroke}"/>')
    def text(x,y,s,size=13,color='#172a46',weight=400):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}">{escape(str(s))}</text>')
    def dot(x,y,r,rad=4.8):
        color=PALETTE[r.get('level') or 'unknown']; ev=r.get('evidence','none'); stroke='#7389a2' if ev in ('historical','campaign') else ('#c2ccd8' if r.get('level') is None else color)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{rad}" fill="{color}" stroke="{stroke}" stroke-width="{1.7 if ev in ("historical","campaign") else .7}"><title>{escape(r["id"]+" | "+(r.get("level") or "Unassessed")+" | "+r["status"])}</title></circle>')
    text(24,36,'AxiomInfer  /  verification atlas',29,weight=700);text(24,59,'Full reviewed inventory  |  maturity levels are scoped, not a completion percentage',14,'#53677f')
    for i,(label,n) in enumerate([('Registered L4 scopes',c['l4']),('Reference scopes',c['scopes']),('Open closure gates',c['open_gates']),('Major obligations',c['major_obligations'])]):
        x=24+i*264;rect(x,77,246,76);text(x+16,110,f'{n:,}',25,'#1d6f49' if i==0 else '#172a46',700);text(x+16,135,label,13,'#53677f')
    x=33
    for level in ['L0','L1','L2','L3','L4','L5','L6','unknown']:
        dot(x,174,dict(id=level,level=None if level=='unknown' else level,status=LEVELS[level]),5.3);text(x+11,178,'Unassessed / open' if level=='unknown' else level,12,'#334155');x+=58 if level!='unknown' else 170
    dot(x,174,dict(id='Supporting evidence',level=None,status='Not certification',evidence='historical'),5.3);text(x+11,178,'Supporting evidence (outline)',12,'#334155')
    y=194
    def section(title,sub,rows):
        nonlocal y
        grouped=defaultdict(list)
        for r in rows:grouped[r['group']].append(r)
        # Same fixed row grid for all inventories; no count clipping.
        cols=55; spacing=13.2; height=58+sum(max(1,(len(items)+cols-1)//cols)*spacing+10 for items in grouped.values())+12
        rect(22,y,1036,height,rx=12);text(42,y+29,title,19,weight=650);text(42,y+48,sub,12,'#586b83'); yy=y+70
        for label,items in grouped.items():
            text(42,yy+4,f'{label}  ({len(items):,})',12,'#334155',550)
            for k,r in enumerate(items):dot(306+(k%cols)*spacing,yy+(k//cols)*spacing,r)
            yy+=max(1,(len(items)+cols-1)//cols)*spacing+10
        y+=height+12
    section('Registered maturity','One dot per exact registered scope; blue L3 is not full-algorithm certification.',v['maturity'])
    section('Closure gates','Every registered scope has six gates; an outline indicates a linked supporting review.',v['gates'])
    section('Major obligations','Full mathematical and implementation closure inventory.',v['obligations'])
    section('Acceptance cases','Frozen expectations; supporting evidence is not final acceptance.',v['acceptance'])
    section('Native and hosted verification','Actual native primitives and complete source-bound hosted suite receipts.',v['native']+v['suites'])
    # The complete proof/case inventory is searchable in the linked HTML; the
    # README remains readable instead of displaying thousands of tiny circles.
    rect(22,y,1036,108,rx=12);text(42,y+28,'Proof and test inventories — explore all items in the HTML',19,weight=650)
    text(42,y+50,f"{c['core']:,} core theorem entries  |  {c['bank']:,} proof-bank targets  |  {c['provider']:,} provider theorem entries",13,'#53677f')
    text(42,y+70,f"Last reviewed audit: {c['reviewed_guards']:,} guards  |  {c['reviewed_audits']:,} theorem audits  |  {c['reviewed_suites']} suites",13,'#53677f')
    text(42,y+90,f"Matching current plans: {c['passed_guards']:,}/{c['guards']:,} guards  |  {c['passed_audits']:,}/{c['theorem_audits']:,} audits  |  {c['matching_suites']}/{c['suite_count']} suites",13,'#53677f');y+=120
    text(24,y+10,'Whole-library L4 remains open. Inventories overlap; do not sum them into a completion percentage.',12,'#53677f');y+=25
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="{int(y+1)}" viewBox="0 0 1080 {int(y+1)}" role="img" aria-labelledby="atlas-title atlas-desc" font-family="Arial, Helvetica, sans-serif"><title id="atlas-title">AxiomInfer verification progress</title><desc id="atlas-desc">{c["scopes"]} scoped maturity entries; {c["open_gates"]} open gates. Whole-library L4 remains open.</desc><rect width="100%" height="100%" fill="#f4f7fb"/>'+''.join(out)+'</svg>\n'


def readme_section(data):
    c=data['counts']; last=data['runs'][-1] if data['runs'] else None
    run=f" Latest reviewed development audit: [run {last['identity']['run_id']}](https://github.com/{REPO}/actions/runs/{last['identity']['run_id']})." if last else ''
    return f'''{BEGIN}
## Verification progress — whole library

[![AxiomInfer whole-library verification atlas: {c['l4']} L4 scopes; {c['open_gates']} open closure gates](docs/verification-progress.svg)](docs/verification-progress.html)

**{c['l4']} registered L4 scopes** · {c['scopes']} reference scopes · {c['open_gates']} open closure gates · {c['major_obligations']} major obligations. **Whole-library L4 remains open.**{run}

[Interactive offline dashboard](docs/verification-progress.html) (download the HTML and open it in a browser). Each circle is one item in its inventory; click to inspect the scope, dependencies, evidence and remaining work. Colors follow AxiomAD: green is registered native L4 for that exact scope, blue is L3, purple L2, amber L1, grey L0 or unassessed. Outlines show supporting evidence, not certification. Counts across overlapping inventories are not a completion percentage.

Regenerate both views after registry changes or successful development audits:

```sh
python scripts/update_verification_progress.py
# After a successful development audit (requires gh and the audited commit locally):
python scripts/update_verification_progress.py --record-run RUN_ID
python scripts/update_verification_progress.py --check
```

See the [dashboard maintenance notes](research/progress/README.md).
{END}'''


def outputs(data):
    template=raw(TEMPLATE).decode(); marker='__AXIOMINFER_PROGRESS_DATA__'
    require(template.count(marker)==1,'invalid HTML template marker')
    payload=json.dumps(data,ensure_ascii=False,sort_keys=True,separators=(',',':')).replace('<','\\u003c').replace('>','\\u003e').replace('&','\\u0026')
    readme=raw('README.md').decode(); section=readme_section(data)
    if BEGIN in readme or END in readme:
        require(readme.count(BEGIN)==readme.count(END)==1 and readme.index(BEGIN)<readme.index(END),'invalid README markers')
        readme=readme[:readme.index(BEGIN)]+section+readme[readme.index(END)+len(END):]
    else:
        anchor='## Build and audit\n';require(readme.count(anchor)==1,'README anchor changed');readme=readme.replace(anchor,section+'\n\n'+anchor)
    return {'README.md':readme,SVG:make_svg(data),HTML:template.replace(marker,payload)}


def main():
    p=argparse.ArgumentParser(description=__doc__);mode=p.add_mutually_exclusive_group();mode.add_argument('--check',action='store_true');mode.add_argument('--record-run');args=p.parse_args()
    contexts=plans()
    if args.record_run:
        r=record_run(args.record_run,contexts); ledger=load(LEDGER); identity=r['identity']; existing=[e for e in ledger['runs'] if e['identity']==identity]
        require(not existing or existing==[r],'conflicting receipt for recorded run')
        if not existing:
            ledger['runs'].append(r);ledger['runs'].sort(key=lambda e:(int(e['identity']['run_id']),e['identity']['attempt']))
            (ROOT/LEDGER).write_text(json.dumps(ledger,sort_keys=True,indent=2)+'\n',encoding='utf-8',newline='\n')
    data=build(contexts); files=outputs(data)
    if args.check:
        stale=[p for p,t in files.items() if not (ROOT/p).is_file() or raw(p)!=t.encode()]
        require(not stale,'stale generated atlas: '+', '.join(stale))
    else:
        for p,t in files.items():(ROOT/p).write_text(t,encoding='utf-8',newline='\n')
    print('Verification atlas:',json.dumps(data['counts'],sort_keys=True))


if __name__=='__main__':
    main()

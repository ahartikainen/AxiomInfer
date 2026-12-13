"""Review the original 26 deferred vectors against verified, scoped receipts.

This is deliberately not a certificate issuer. A reviewed vector may be
ready for independent acceptance review while its family-wide proof gates
remain open. Only IDs returned by hosted.verify_report may count as passing.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path('verification/pre-rust/acceptance-review.json')
SPEC = Path('verification/pre-rust/deferred-cases.json')


def canonical_hash(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()


def validate(plans, root=ROOT):
    raw=json.loads((root/MANIFEST).read_text(encoding='utf-8'))
    specs=json.loads((root/SPEC).read_text(encoding='utf-8'))['cases']
    spec_by_id={s['id']:s for s in specs}
    entries=raw['cases']
    if raw['schema_version']!=1 or len(entries)!=len(spec_by_id) or {e['id'] for e in entries}!=set(spec_by_id):
        raise ValueError('acceptance inventory mismatch')
    seen=set()
    for e in entries:
        cid=e['id']
        if cid in seen or e['spec_sha256']!=canonical_hash(spec_by_id[cid]):
            raise ValueError('duplicate or changed acceptance specification: '+cid)
        seen.add(cid)
        if e['match'] not in ('frozen_vector','scoped_partial','missing') or not e['remaining']:
            raise ValueError('invalid review classification: '+cid)
        if (e['match']=='missing') != (not e['evidence']):
            raise ValueError('evidence classification mismatch: '+cid)
        for link in e['evidence']:
            plan=plans[link['suite']]
            ids=link['case_ids'];names=link['theorems']
            available={i for sh in plan['shards'] for i in sh['case_ids']}
            if (not ids or len(ids)!=len(set(ids)) or not set(ids)<=available
                    or len(names)!=len(set(names)) or not set(names)<=set(plan['theorems'])):
                raise ValueError('invalid evidence link: '+cid)
    return entries


def evaluate(plans, verified, root=ROOT):
    """Consume only the per-suite results of the existing receipt verifier.

    Never convert a missing, invalid, timed-out, or not-run case to success.
    Count exact case identifiers rather than suite-wide test totals.
    """
    rows=[]
    for e in validate(plans,root):
        links=[]
        for link in e['evidence']:
            r=verified.get(link['suite'],{})
            ids=set(r.get('passed_ids',[])) if r.get('status') in ('passed','incomplete') else set()
            names=set(r.get('checked_names',[])) if r.get('status') in ('passed','incomplete') else set()
            missing_ids=sorted(set(link['case_ids'])-ids)
            missing_names=sorted(set(link['theorems'])-names)
            links.append({'suite':link['suite'],'required_cases':len(link['case_ids']),
                          'passing_cases':len(link['case_ids'])-len(missing_ids),
                          'missing_cases':missing_ids,'missing_theorems':missing_names})
        complete=bool(links) and all(not x['missing_cases'] and not x['missing_theorems'] for x in links)
        if not links: status='no_linked_executable_evidence'
        elif not complete: status='linked_evidence_incomplete'
        elif e['match']=='frozen_vector': status='frozen_vector_ready_for_independent_review'
        else: status='scoped_partial_evidence_passed'
        rows.append({'id':e['id'],'spec_sha256':e['spec_sha256'],'status':status,
                     'match':e['match'],'evidence':links,'remaining':e['remaining'],
                     'certification_closed':False})
    counts={status:sum(r['status']==status for r in rows) for status in sorted({r['status'] for r in rows})}
    return {'policy':'Linked checked evidence only. No acceptance or certification gate is automatically promoted.',
            'manifest_sha256':hashlib.sha256((root/MANIFEST).read_bytes()).hexdigest(),
            'counts':counts,'cases':rows,'ready_for_full_rust':False,'native_l4':0}

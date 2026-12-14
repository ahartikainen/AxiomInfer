"""Deterministic, fail-closed Round 93 L4 worklist, not a certificate issuer.

Every original scope/gate and acceptance specification remains present and open.
The task counts are registry counts, not counts of missing theorems. New native
operations, dependencies and machine-specific obligations will expand as the
backend grows.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PLAN = Path('verification/round93/l4-worklist.json')
FOUNDATION = Path('AxiomInferNativeReference/Foundation.lean')
RUST_SOURCE = Path('native/src/lib.rs')
PREFIX = 'AxiomInfer.NativeReference.'
GATES = ('reference-completeness', 'numerical-completeness', 'native-source-ir',
         'native-refinement', 'transitive-dependencies', 'build-attestation')
# Full implemented public inference-function inventory. Derived trait methods and
# compiler/std machinery are dependencies, not certified functions.
FUNCTIONS = {
    'add64': ('add64', ['add64_some', 'add64_none', 'mir_add64_refines'], ['F01', 'L401'], ['word64_mh']),
    'sub64': ('sub64', ['sub64_some', 'sub64_none', 'sub64_refines', 'mir_sub64_refines'], ['F01', 'L401'], ['word64_mh']),
    'mul64': ('mul64', ['mul64_some', 'mul64_none', 'mir_mul64_refines'], ['F01', 'L401'], ['word64_mh']),
    'mh64': ('mhRaw', ['mh_raw_valid', 'mh_raw_invalid_iff', 'mh_checked_accept_iff', 'mh_checked_reject_iff', 'mh_checked_ambiguous_iff', 'mh_checked_overflow_iff', 'mh_accept_reference', 'mh_reject_reference'], ['P01', 'F02', 'L401'], ['word64_mh', 'grid_mh']),
    'select_rank': ('selectWord', ['select_word_refines', 'select_word_none', 'select_word_interval'], ['S01', 'E01', 'L401'], ['categorical_rank']),
    'bounded_rank': ('rankWord', ['rank_invalid_iff', 'rank_retry_iff', 'rank_word_refines', 'rank_word_capacity', 'rank_word_count', 'rank_cutoff_capacity', 'rank_full_word'], ['E01', 'S01', 'L401'], ['categorical_rank', 'random_pair_codec']),
    'pack_pair': ('AxiomInfer.Execution.packPair', ['pack_pair_exact', 'pack_pair_failure', 'pack_pair_intermediate_fits'], ['E01', 'L401'], ['random_pair_codec']),
    'encode_address': ('encode', ['pack32_value', 'decode_encode', 'encode_injective'], ['E01', 'E02', 'L401'], ['random_pair_codec', 'independent_schedule']),
    'decode_address': ('decode', ['decode_encode'], ['E01', 'E02', 'L401'], ['random_pair_codec']),
    'resample_one': ('resampleOne', ['accumulate_exact', 'accumulate_intermediate_fits', 'resample_zero_iff', 'resample_overflow_iff', 'resample_retry_iff', 'resample_no_inconsistent', 'resample_one_refines', 'resample_ancestor_sound', 'resample_ancestor_count'], ['S01', 'E01', 'F01', 'L401'], ['smc_numeric', 'finite_particle_step', 'categorical_rank']),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(root=ROOT):
    root = Path(root)
    files = ['verification/l4-coverage.json', 'verification/l4-workplan.json', 'verification/levels.json',
             'verification/pre-rust/deferred-cases.json', 'verification/pre-rust/acceptance-review.json',
             FOUNDATION.as_posix(), RUST_SOURCE.as_posix(), 'native/Cargo.toml', 'native/Cargo.lock']
    def read(name):
        return json.loads((root/name).read_text(encoding='utf-8'))
    coverage, workplan, levels, deferred, acceptance = map(read, files[:5])
    actual = {x['id']: x for x in levels['components']}
    specs = {x['id']: x for x in deferred['cases']}
    reviews = {x['id']: x for x in acceptance['cases']}
    work = {x['id']: x for x in workplan['obligations']}
    obligations = {x['id']: x for x in coverage['obligations']}
    groups = coverage['groups']
    if set(work) != set(obligations) or set(actual) != {x['id'] for x in coverage['components']} or set(specs) != set(reviews):
        raise ValueError('baseline L4 worklist inventory mismatch')
    if levels['native_l4'] or any(x['level']=='L4' for x in actual.values()):
        raise ValueError('this baseline worklist does not authorize promotion')
    src = (root/RUST_SOURCE).read_text(encoding='utf-8')
    found = re.findall(r'(?m)^pub fn (\w+)\(', src)
    if set(found) != set(FUNCTIONS) or len(found) != len(FUNCTIONS):
        raise ValueError('native public function inventory changed; review actual implementations')
    theorems = set(re.findall(r'(?m)^theorem (\w+)\b', (root/FOUNDATION).read_text(encoding='utf-8')))
    native = []
    for name, (ref, names, obs, scopes) in FUNCTIONS.items():
        if not set(names) <= theorems or not set(obs)<=set(work) or not set(scopes)<=set(actual):
            raise ValueError('unbound native function evidence: '+name)
        native.append({'function':name,'source':RUST_SOURCE.as_posix(),'source_sha256':digest(root/RUST_SOURCE),
                       'reference':ref if ref.startswith('AxiomInfer.') else PREFIX+ref,
                       'reference_source':FOUNDATION.as_posix(),'reference_sha256':digest(root/FOUNDATION),
                       'reference_theorems':[PREFIX+n for n in names], 'obligations':obs,'scopes':scopes,
                       'target':'x86_64-unknown-linux-gnu','backend':'cpuSerial',
                       'mir_plan':'strict checked-arithmetic template' if name in ('add64','sub64','mul64') else 'inventory only; checked MIR semantics missing',
                       'native_refinement':'open','status':'implemented-candidate-not-certified'})
    gate_tasks=[]
    for scope in coverage['components']:
        sid=scope['id']; group=scope['group']; baseline=actual[sid]
        if set(scope['gate_status']) != set(GATES) or any(v!='open' for v in scope['gate_status'].values()):
            raise ValueError('gate baseline changed; independent closure review required: '+sid)
        obs=[o for o,v in obligations.items() if v['group']==group]
        shared=['F01','F02','L201','L401','B01']
        if group in ('hmc','nuts','rmhmc','optimization','vi','ad'):
            shared+=['AD01','AD02']
        if group in ('probability','hmc','nuts','rmhmc','vi','smc','rng','execution'):
            shared+=['E01','E02']
        for gate in GATES:
            if gate=='reference-completeness':
                deps=[]; req=groups[group]['reference']
            elif gate=='numerical-completeness':
                deps=[GATES[0]]; req=groups[group]['numeric']
            elif gate=='native-source-ir':
                deps=[]; req=groups[group]['native']
            elif gate=='native-refinement':
                deps=list(GATES[:3]); req='Prove actual extracted control flow and all success/failure paths refine the reviewed mathematical and numerical reference, including memory and trace.'
            elif gate=='transitive-dependencies':
                deps=[GATES[1],GATES[2]]; req='Close all actually used primitive, model, AD, RNG, standard-library, ownership, runtime and numerical contracts with a reviewed trust boundary.'
            else:
                deps=list(GATES[:-1]); req='Replay all checked evidence on the same extracted source and build; record compiler, target, features, approved axioms, regression and provenance.'
            gate_tasks.append({'id':sid+':'+gate,'scope':sid,'group':group,'gate':gate,'status':'open',
                               'baseline_level':baseline['level'],'depends_on':[sid+':'+d for d in deps],
                               'obligations':sorted(set(obs+shared)), 'requirement':req,
                               'closure_standard':coverage['gates'][gate],
                               'reference_sources':scope['reference_sources'],
                               'native_candidates':[r['function'] for r in native if sid in r['scopes']]})
    if len({r['id'] for r in gate_tasks}) != len(actual)*len(GATES):
        raise ValueError('incomplete or duplicate gate worklist')
    return {'schema_version':1,'policy':'Worklist and scoped implementation links only. Counts are not theorem counts; no gate is closed. CPU serial first; parallel/GPU/hybrid are independent obligations.',
            'source_sha256':{name:digest(root/name) for name in files},
            'counts':{'scopes':len(actual),'major_obligations':len(work),'acceptance_specs':len(specs),
                      'reference_numerical_gates':2*len(actual),'native_gates':4*len(actual),
                      'open_gates':len(gate_tasks),'native_candidates':len(native),'native_l4':0},
            'major_obligations':[{**v,'depends_on':obligations[k]['depends']} for k,v in work.items()],
            'acceptance_specs':[{'id':k,'suite':v['suite'],'frozen_expectation':v['expected'],'review':reviews[k]['match'],
                                 'remaining':reviews[k]['remaining'],'status':'open'} for k,v in specs.items()],
            'gate_tasks':gate_tasks,'native_functions':native,
            'next_shared_dependencies':['Bind audited AxiomAD revision and derivative/FFI contracts (AD01/AD02).',
              'Extend strict extraction into independently checked actual Rust semantics (L401).',
              'Bind FloatSpec and real machine rounding operations (F01/F02).',
              'Implement an addressed random-bit generator; prove replay and separate its statistical assumptions (E01).',
              'Finish family-wide Lean reference laws and acceptance cases before full backend integration (L201).',
              'Verify complete CPU serial paths; only then verify parallel and GPU independently (E02/E03/E04).']}


def check(root=ROOT):
    actual=build(root)
    if json.loads((root/PLAN).read_text(encoding='utf-8'))!=actual:
        raise ValueError('L4 worklist drift; review and regenerate')
    return actual


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('command', choices=['generate','check'])
    a=p.parse_args()
    if a.command=='generate':
        data=build(); (ROOT/PLAN).write_text(json.dumps(data,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    else:
        data=check()
    print(json.dumps(data['counts'],sort_keys=True))

if __name__=='__main__':main()

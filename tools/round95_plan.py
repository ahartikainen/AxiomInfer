"""Round 95 evidence map. A theorem link is a candidate, never gate closure.

The frozen Round 93 inventory remains authoritative for all 378 gate IDs.
This ledger adds scoped proof links and concrete outstanding work. In
particular a handwritten word-loop model is NOT an extracted Rust program.
"""
from pathlib import Path
import hashlib
import json
import re
import argparse
from . import round95_cases as cases

ROOT = cases.ROOT
BASE = Path('verification/round93/l4-worklist.json')
OUT = Path('verification/round95/l4-status.json')

# Review links are deliberately explicit. Each remaining clause states the
# premises/implementation/certification not established by the linked proof.
REVIEW = {
    'P01': ('mh_branch_refines mh_branch_valid evolve_invariant', 'Complete measurable normalized target and general proposal/reverse-flux/failure laws; connect actual MH kernel and all numerical branches.'),
    'P02': ('evolve_nonnegative evolve_mass evolve_invariant finite_path_perturbation finite_path_observable finite_invariant_unique', 'Establish minorization and residual-kernel premises for actual kernels; prove general-state irreducibility, aperiodicity, drift and mixing where claimed.'),
    'H01': ('', 'Bind actual native shears, momentum flip, reversible volume-preserving trajectory order and zero-step/exceptional paths to existing exact proofs.'),
    'H02': ('', 'Bind the actual Gaussian source, mass/metric factorization, momentum refresh and complete marginal-invariant HMC transition.'),
    'H03': ('hmc_integrate_error hmc_budget_nonnegative affine_budget_bound varying_budget_bound', 'General vector/matrix symplectic integration error, local machine error certificates, actual trajectory and derivative/cache correspondence; scalar proof is conditional.'),
    'H04': ('', 'Complete adaptation of dense mass and step size, finite warmup stopping, invalid covariance regularization, production freezing and native state/refinement.'),
    'N01': ('rank_tree_join_valid rank_tree_valid_summary rank_tree_select_refines rank_tree_select_none rank_tree_select_nonzero rank_tree_checked_invalid rank_tree_checked_refines', 'Bind dynamic tree generation, validity/divergence/U-turn and stable numerical weight computation to the cached-tree selector, including actual native tree code.'),
    'N02': ('rank_tree_select_count rank_tree_select_refines rank_wide_retry_count', 'Prove complete dynamic trajectory law, rerooting/stopping, momentum and candidate selection invariance; the exact count covers only a given admitted finite tree.'),
    'R01': ('', 'Finish general dense SoftAbs calculus at zero, crossings/repeated eigenvalues, SPD and actual spectral solver and derivative enclosures.'),
    'R02': ('', 'Bind model Hessian/HVP/third derivatives, metric solve/logdet, force, Gaussian conditional momentum and energy to concrete provider and numerical algorithm.'),
    'R03': ('inexact_fixed_point_path inexact_metric_trajectory', 'Prove the actual coupled implicit branch exists and is unique on its domain, reverse matching, volume preservation and MH invariance; contraction and error premises are not yet proved for it.'),
    'R04': ('inexact_fixed_point_path affine_budget_contracting affine_budget_error_floor varying_budget_monotone', 'Supply actual residual/spectral/force error bounds, verified precision escalation and source-to-position laws, including proved exclusion versus unresolved arithmetic.'),
    'O01': ('stationarity_prefix stationarity_summable stationarity_vanishes', 'Derive descent and residual premises from actual Armijo/GD steps, smoothness and line-search/termination policy; connect concrete rounded updates.'),
    'O02': ('stationarity_prefix stationarity_summable stationarity_vanishes', 'Complete L-BFGS memory/curvature and two-loop direction, safeguarded line search and sufficient-decrease proof for actual updates and their numerical refinement.'),
    'O03': ('stationarity_prefix stationarity_summable stationarity_vanishes', 'Complete trust-region CG radius updates, negative-curvature handling, accepted reduction and global convergence for the actual HVP/CG implementation.'),
    'V01': ('', 'Complete measure-level Gaussian reparameterization, entropy/Jacobian, ELBO/KL and interchange of derivative and expectation under explicit regularity assumptions.'),
    'V02': ('stationarity_prefix weighted_stationarity_frequent', 'Derive the weighted budget from actual stochastic updates, noise law, conditional unbiasedness, variance and learning-rate hypotheses; establish stronger convergence only under sufficient conditions.'),
    'S01': ('scan_zero_refines scan_zero_none rank_wide_refines rank_wide_retry_count bounded_rank_retry_count resample_loop_refines resample_loop_total resample_loop_count resample_attempt_retry resample_tape_ancestor', 'Connect concrete random-source law and independent/conditional offspring joint law, mutation and real normalized weights; checked integer rank counts do not prove PRNG independence.'),
    'S02': ('', 'Complete adaptive/pilot annealing and general continuous bootstrap/Feynman-Kac evidence/convergence, ESS, normalized weights and mutation/resampling under actual random-source resolution.'),
    'S03': ('', 'Implement and prove snapshot ownership, barriers, synchronized ancestry, resampling schedule, adaptive policy and serial/parallel semantics for the real implementation.'),
    'AD01': ('', 'Select and lock actual audited AxiomAD revision; prove graph/model and value/gradient/HVP/Hessian/higher derivative mapping, shape, coordinate order and numerical contracts.'),
    'AD02': ('', 'Implement and prove FFI/native tape ownership, lifetime/reset, immutable graph sharing, mutable buffers, identity and cache/batch trace correspondence.'),
    'E01': ('narrow_unsigned_some narrow_unsigned_none pack_loop_refines pack_loop_exact pack_loop_failure rank_wide_refines rank_wide_cutoff_fits rank_wide_cast_exact rank_wide_divisor decode_casts_exact encode_decode first_resolved_none first_resolved_prefix first_resolved_append resample_attempt_retry resample_tape_ancestor', 'Implement a native PRNG and checked counters; prove its specified source/variate/retry/replay semantics and ideal-vs-pseudorandom distinction. Address injectivity is not independence.'),
    'E02': ('scan_from_refines scan_from_range scan_from_no_index_overflow', 'Implement actual serial lane scheduling, ownership and failure atomicity; independently prove parallel schedules, barriers, race freedom and reduction refinement.'),
    'E03': ('', 'Implement GPU and hybrid backends and prove actual transfer, aliasing, indexing, reduction, masking, exception and memory semantics; keep unsupported until established.'),
    'E04': ('', 'Implement a fail-closed capability planner and prove model/backend certificate admissibility and target-law safety of any adaptive selection.'),
    'F01': ('narrow_unsigned_some narrow_unsigned_none rank_wide_cutoff_fits rank_wide_cast_exact affine_budget_nonnegative varying_budget_monotone', 'Bind actual FloatSpec/AxiomAD formats and operations, IEEE exceptional values/rounding, elementary functions and reductions, mixed precision and all native inference arithmetic.'),
    'F02': ('mh_branch_refines resample_attempt_retry first_resolved_prefix first_resolved_append affine_budget_bound affine_budget_formula affine_budget_contracting affine_budget_error_floor varying_budget_bound varying_budget_monotone inexact_metric_trajectory hmc_integrate_error finite_path_perturbation', 'Establish concrete per-algorithm certified local errors, model-domain assumptions, same-address precision sequence and exact branch/failure/refinement including unresolved boundaries.'),
    'L201': ('rank_tree_checked_refines resample_loop_refines first_resolved_prefix hmc_integrate_error', 'Complete integrated executable Lean references and actual transition semantics for all supported algorithms, and review each of the 26 frozen acceptance specifications.'),
    'L401': ('pack_loop_refines scan_zero_refines rank_wide_refines resample_loop_refines mh_branch_refines decode_casts_exact encode_decode', 'Round 93 has ten CPU-serial primitives. Extract the actual Rust control flow/IR and independently prove semantics and compiler correspondence; complete native algorithm bodies, FFI and transitive closure. The linked models are handwritten.'),
    'B01': ('', 'Freeze PosteriorDB and nuts-rs baseline, independent SBC/invariance and mutation tests, and source-bound edge/shape cases. Round 95 adds exact bounded guards but is not a statistical validation campaign.'),
    'B02': ('', 'Run reproducible accuracy-gated same-model/same-seed benchmarks for actual supported native backends; do not substitute a theorem or candidate microbenchmark for measured performance.'),
}

# Additional group-specific links are only included in reference/numerical
# rows. Do not copy reference proofs to unrelated native attestation gates.
GROUPS = {
    'probability': ['P01','P02'], 'hmc': ['H03'], 'nuts': ['N01','N02'],
    'rmhmc': ['R03','R04'], 'optimization': ['O01','O02','O03'],
    'vi': ['V02'], 'smc': ['S01'], 'rng': ['E01'], 'execution': ['E02'],
    'numerics': ['F01','F02'], 'ad': ['AD01','AD02'],
}

MODELS = {
    'pack_pair': ['pack_loop_refines','pack_loop_exact','pack_loop_failure'],
    'select_rank': ['scan_zero_refines','scan_from_no_index_overflow'],
    'bounded_rank': ['rank_wide_refines','rank_wide_cutoff_fits','rank_wide_cast_exact','rank_wide_retry_count'],
    'mh64': ['mh_branch_refines'],
    'resample_one': ['resample_loop_refines','resample_loop_count','resample_loop_total'],
    'encode_address': ['encode_decode'],
    'decode_address': ['decode_casts_exact','encode_decode'],
}


def digest(p):
    return hashlib.sha256((ROOT/p).read_bytes()).hexdigest()


def build():
    base=json.loads((ROOT/BASE).read_text())
    inventory={}
    for src in cases.SOURCES:
        for name in re.findall(r'(?m)^theorem (\w+)\b',(ROOT/src).read_text()):
            if name in inventory:
                raise ValueError('duplicate theorem '+name)
            inventory[name]={'name':cases.PREFIX+name,'source':src.as_posix(),'source_sha256':digest(src),
                             'status':'candidate_pending_independent_review'}
    def links(names):
        return [inventory[n]['name'] for n in names]
    if set(REVIEW) != {o['id'] for o in base['major_obligations']}:
        raise ValueError('obligation inventory mismatch')
    # Every declaration appears in at least one obligation review, without
    # requiring that overlapping links correspond to independent theorems.
    used={n for names,_ in REVIEW.values() for n in names.split()}
    if used != set(inventory):
        raise ValueError('unlinked or unknown theorem '+str((used-set(inventory),set(inventory)-used)))
    obligations=[]
    for o in base['major_obligations']:
        names,remaining=REVIEW[o['id']]
        obligations.append({**o,'round95_candidate_theorems':links(names.split()),
                            'round95_remaining':remaining,'after':'open-for-l4'})
    gates=[]
    for row in base['gate_tasks']:
        ids=[]
        if row['gate'] in {'reference-completeness','numerical-completeness'}:
            ids=[i for i in GROUPS.get(row['group'],[]) if i in row['obligations'] and REVIEW[i][0]]
        gates.append({**row,'before':row['status'],'after':row['status'],
                      'related_obligation_reviews':ids,
                      'round95_candidate_links_are_scope_review_only':True})
    native=[]
    for n in base['native_functions']:
        native.append({**n,'round95_handwritten_model_theorems':links(MODELS.get(n['function'],[])),
                       'remaining':'Independently checked extraction, compiler/target semantics, transitive dependency closure and build attestation remain open.'})
    return dict(schema_version=1,policy='Candidate proof inventory; not a certification receipt. Every original gate and acceptance specification stays open; proof links require actual scope and assumption review.',
                baseline_source=BASE.as_posix(),baseline_sha256=digest(BASE),counts={**base['counts'], 'round95_theorems':len(inventory), 'round95_guards':len(json.loads(cases.build()[1])['cases']), 'closed_in_round95':0,
                'obligations_with_new_proof_links':sum(bool(x['round95_candidate_theorems']) for x in obligations)},
                theorem_inventory=list(inventory.values()),major_obligations=obligations,gate_tasks=gates,
                acceptance_specs=base['acceptance_specs'],native_functions=native,
                next_shared_dependencies=base['next_shared_dependencies'])


def main():
    p=argparse.ArgumentParser();p.add_argument('action',choices=['generate','check']);a=p.parse_args()
    text=json.dumps(build(),indent=2,sort_keys=True)+'\n'
    if a.action=='generate':
        (ROOT/OUT).write_text(text,encoding='utf-8')
    elif (ROOT/OUT).read_text(encoding='utf-8') != text:
        raise SystemExit('Round 95 ledger drift')
    print(json.loads(text)['counts'])


if __name__=='__main__':
    main()

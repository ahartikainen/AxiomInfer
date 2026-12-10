# Round 34: fixed-schedule continuous SMC L3

Baseline: Round 33, commit `492a50e5352547457a952b60c2e77c8b271c7fbd`, tree `972d8d5e8ba6f1b916fccaf85adf112039e123b2`. All 142 previous Lean module source hashes are unchanged.

## Checked additions

- `SMC.MultistageTape` (8 theorems): measurable state-dependent ancestor selection and population maps, normalized mutation law with independent ancestor/mutation lanes, zero-mass fallback, the scaled step pushforward and sequential independent stage-tape law. The composed law agrees with the existing continuous Markov population/evidence law and inherits the unbiased unnormalized estimator identity.
- `SMC.RunResolution` (7): positive-weight stage convergence under sound tightening weight/uniform intervals, strict inverse-CDF cell boundaries, and eventually successful mutation certificates. Exact extinction requires a nonpositive upper bound, not mere convergence towards zero. A finite local certificate trace gives eventual complete-run success at common precision. The executable precision search returns only a successful attempt; its refinement assumes all attempts enclose the same exact tape.
- `SMC.TapeRefinement` (8): deterministic replay using the same scaled stage map as the probability law, preservation of finite evidence and absorbing zero, exact-reference replay, and enclosure of the ideal tape estimator by a returned numerical evidence interval (including zero on certified extinction).

## L3 scope and limitations

The new `smc_fixed_schedule_continuous` scope combines mathematical probability law, exact replay and executable interval refinement for a fixed finite schedule and nonempty particle population. Valid jointly measurable mutation realizations, certified input oracles, and local eventual success hypotheses are explicit. The probability law is a sequential product pushforward, not a separately proved one-shot product over all raw tape indices. The unbiasedness result concerns the ideal estimator, not the conditional distribution of successful numerical runs. A general unconditional almost-sure numerical termination theorem, adaptive scheduling, constructive generic mutation sampler, bootstrap-specific model contracts, convergence and variance, rounded point output and native implementation remain outside the scope. Four broad family entries remain L0, and the 48 existing L3 scopes are preserved. No L4 or Rust changes.

## Validation

All three new modules compiled with Lean 4.36.0 and pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 23 new theorem declarations were freshly checked with `#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occurred. All 11 new scoped Lean guards and the existing 92 Python regression tests passed. Prior 1084 theorem and 441 guard records are retained, not freshly replayed. Prior source hashes and dependency locks match the Round 33 evidence. A full Lake rebuild was not completed; style and deprecation warnings remain. The full guarded RMHMC trajectory bridge and finite-trajectory composition drafts were not included: their dependency rebuild and compilation did not complete within the current memory-constrained environment. No new RMHMC verification claim is made.

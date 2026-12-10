# Round 39: normalized SMC and compatible adaptive scheduling

Baseline: Round 38, commit `9f2433f5f76de79b6f39e9c6798661814c86ec8f`, tree `699445d95b2d85ee44941494405059a15f02dcd5`.

## Checked additions

- `SMC.NormalizedConvergence` (7 theorem declarations).
- `SMC.AdaptiveSchedule` (11 theorem declarations).
- `SMC.AdaptiveVariance` (8 theorem declarations).
- `SMC.AdaptiveConvergence` (6 theorem declarations).

For bounded nonnegative measurable tests, bounded potentials and a fixed finite
reference schedule, write a = gamma_T(f) and z = gamma_T(1) > 0. For delta > 0
let t = min(z/2, delta*z/(2*(1+abs(a/z)))). If both estimated unnormalized
quantities are within t of their true values, estimated evidence is positive
and the actual empirical population test differs from a/z by less than delta.
The failure event includes zero evidence, and has probability bounded by the
sum of the numerator and evidence Chebyshev bounds. It tends to zero as N
increases. There is no independence assumption on these two estimators.

The adaptive ideal kernel chooses a reference stage or an optional alternative
stage, on a measurable set of incoming scaled populations. A missing alternative
is a genuine identity skip. For each stage and terminal test f, compatibility
requires the empirical average of the selected alternative's backward test to
equal the reference backward-test average on the populations where it is used.
The actual adaptive Markov kernels preserve probability and the reference
unnormalized first moment under this condition. Unit-potential identity-mutation
resampling is compatible with a genuine skip for every measurable continuation
test. A common finite potential bound M >= 1 gives the fixed-horizon second
moment bound E[Ghat^2] <= G^2 + (T+1)(M^T B)^2/N (including initial sampling).
The real L2, variance, Chebyshev and normalized concentration results hold
for these compatible adaptive kernels as well. If the policies vary with N
but have the same finite reference schedule, uniform bounds, positive true
evidence and compatibility for both f and one, the normalized error event
converges to zero in probability.

## Counterexample and scope

An independent exact-rational regression example chooses between two one-stage
schedules with equal evidence and equal terminal distributions using a single
incoming particle. The weights of the schedules are (3/2, 1/2) and (1/2, 3/2),
and both mutation kernels reset to the same fair coin. With a fair-coin initial
particle each fixed schedule has evidence 1, but choosing the larger weight
on the observed state gives expected evidence 3/2. Predictability and equality
of unconditional targets alone are insufficient for unbiasedness.

These are ideal-law mathematical guarantees, extending the existing fixed
schedule L3 scope rather than declaring adaptive numerical L3. No arbitrary
adaptive annealing, general ESS-based resampling policy, adaptive source-tape
or interval-branch refinement, unconditional numerical termination, general
unbounded test/potential convergence, bootstrap-specific contract, CLT, growing
horizon, rounded point law, or native execution correspondence is established.
A ratio estimator need not be finite-sample unbiased. No broad L0 family is
promoted and no new native L4 claim is introduced.

## Validation

All 4 new modules compiled with Lean 4.36.0 and pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 32 new theorems passed the scoped axiom
audit; all 155 previous module hashes and dependency locks are unchanged.
Four new independent exact-rational regression tests passed, including
extinction, zero true evidence, predictable skip and biased naive adaptation.
All 100 Python tests passed. No new executable Lean guards are claimed.
Prior audit records are retained, not freshly replayed. Full Lake rebuild
remains outstanding; style/deprecation warnings remain.

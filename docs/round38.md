# Round 38: continuous SMC multistage variance and convergence

Baseline: Round 37, commit `2ca6b8284efe51a1029c51d19de010b9c5f0aa98`, tree `ce90f442038b4e62beb1350d56d11fa39bc895ff`.

## Checked additions

- `SMC.SecondMoment` (5 theorems): uniform empirical and probability-integral bounds, real/nonnegative average correspondence, actual independent offspring second-moment inequality, and evidence-scaled second-moment inequality for the existing Markov kernel, including extinction.
- `SMC.MultistageVariance` (7): backward Feynman-Kac test bounds, next-evidence scale and second-moment bounds, conditional-to-unconditional integration, induction over the actual fixed schedule of scaled Markov kernels for any initial law, and the independent-initialization contribution.
- `SMC.RunConvergence` (5): initial probability law, real L2 integrability and exact mean, finite-horizon variance and Chebyshev bounds, evidence concentration and convergence in probability.

For N > 0 independently initialized particles and T fixed stages, let M be a finite common bound on the nonnegative stage potentials and B a finite bound on a nonnegative measurable test f. The true unnormalized estimator Ghat and its Feynman-Kac target G obey E[Ghat] = G and Var(Ghat) <= (T+1)(M^T B)^2/N. The deviation probability at positive threshold delta is at most that variance bound divided by delta^2. The bound also holds when extinction is possible, when M < 1, and for an empty stage schedule. The evidence-specific convergence theorem takes f = 1 and N to infinity for a fixed schedule. The proof uses independent draws **within** a stage conditional on its incoming population; successive populations need not be independent.

## Scope and limitations

This strengthens the existing `smc_fixed_schedule_continuous` L3 entry; it does not create a duplicate scope or promote the broad SMC family. The bound concerns the exact ideal estimator of the actual continuous population law. Numerical outputs are still enclosures under the existing same-tape oracle contracts. No result conditional on numerical success, almost-sure numerical termination, general unbounded potentials/tests, normalized ratio, adaptive scheduling, bootstrap-specific model contracts, growing-horizon limits, CLT, rounded point law or native execution correspondence is established here. No Rust changes or L4 claims.

## Validation

All three new modules compiled with Lean 4.36.0 and pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is a targeted build, not a full Lake rebuild. All 17 new theorem declarations are freshly checked by the scoped axiom audit; previous records are retained, not freshly replayed. Four independent exact-rational Python regression tests cover nonconstant three-stage weights, absorbing extinction, empty schedules and potentials below one. All 96 Python tests pass. No new executable Lean guards are claimed for these noncomputable measure-theoretic results. All 152 previous module source hashes and dependency locks are unchanged. Some style warnings remain.

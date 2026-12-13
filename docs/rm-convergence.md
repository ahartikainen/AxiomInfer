# RMHMC numerical convergence (Round 76)

The retained Round 75 Actions report establishes all 13 completion-provider
proofs, at the reference level. It does not imply unconditional completion.
The original proof-bank context, integrated modules and previous provider
registries are unchanged.

The new convergence extension proves:

* A decreasing finite-prefix numerical-failure event; its measurability is
  derived from measurable individual failure events. Conditional completion
  on independent tapes lifts to the joint measure, and failure mass tends to
  zero for finite measures. There is no uniform precision or rate claim.
* A direct rational logarithm enclosure using `t=(x-1)/(x+1)` and the finite
  odd-power series. The explicit two-sided remainder is
  `2 * |t|^(2*n+1)/(1-t^2)`. For positive rational endpoints this avoids an
  inconclusive exponential bisection. On tightening positive inputs the
  interval oracle is eventually available and its endpoints tend to log(x).
* Three model-level candidate theorems connecting the generic joint-source
  result to `providerCompletionSearch` and the capped pair-source law. The
  actual attempt schedule is assumed to have measurable failure events,
  almost-sure per-tape progress, and tightening acceptance-log bounds.

The direct series oracle is standalone: it has not replaced `logInterval`
inside Gaussian sampling, energy, or SoftAbs computations. It is an exact
rational reference, not a high-performance native implementation. Tiny or
huge positive arguments may require many terms. A future range-reduced
implementation can refine this reference.

Remaining obligations include constructing raw draws/intervals from a
measurable source, integrating the new log evaluator into the actual capped
Gaussian tape, proving the convergence of other elementary, spectral,
model-energy and implicit-root oracles, and proving progress away from
exceptional branch boundaries. Native AxiomAD binding and source-to-native
refinement are still open. No L4 scope is promoted.

From Round 77, run `AxiomInfer development audit` (no manual parameters). The workflow
rebuilds the prior completion dependency chain, checks the bound registry,
compiles the new modules with warnings as errors, checks the declared axioms,
and uploads one audit ZIP including nested diagnostics.

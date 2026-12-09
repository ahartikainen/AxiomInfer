# Round 9: continuous-weight numerical refinement

This round stays Lean-first. `L3` denotes only the specific numerical
reference scope in `verification/levels.json`, not a production sampler or
an unconditional floating-point guarantee. All new proof obligations use
explicit hypotheses rather than new axioms.

## New reference definitions and mathematical results

- `Probability.RealCategorical`: real prefix masses, unique half-open
  selection cells, the exact uniform probability of each cell, and rational
  interval selection soundness. A zero-weight cell is empty. Failed interval
  comparison does not imply a rejected transition or a replacement draw.
- `Numerics.ExpBox`: interval exponential and nonnegative weight clipping.
- `MCMC.RealMetropolis`: cross-multiplied acceptance avoids dividing by a
  possibly tiny forward flux. The real-weight proposal and acceptance
  numerical operations refine the ideal finite MH transition for the same
  draws. The exact off-diagonal probability is derived under normalized
  proposal rows and independent uniforms.
- `MCMC.HMC.GeneralRepeated`: arbitrary finite HMC reference paths with
  interval gradient, drift, energy and log-uniform oracles. Full interval
  states feed back into the reference path; a final tolerance-checked
  rational readout does not feed back as a rounded state.
- `MCMC.NUTS.NumericalWindow`: reverse anchor integration, forward ordered
  leaves, interval momentum sums, recursive U-turn admissibility, real
  Boltzmann selection and an enclosing phase output. The uniform-cell
  probabilities are exactly the `windowMass` of the previously verified
  conservative stopped-dyadic phase kernel. This is intentionally a
  recomputing reference, not an optimized incremental tree.
- `MCMC.RMHMC.SoftAbsSmooth`: scalar analyticity everywhere for positive
  alpha, including exact derivative zero at the removable singularity.
- `MCMC.RMHMC.SoftAbsBox`: globally valid positive lower and upper bounds,
  including eigenvalue intervals crossing zero; numerical diagonal solve
  and log determinant from the same interval metric. The coarse bound is
  not always tight away from zero.
- `MCMC.RMHMC.ConditionalMomentum`: normalized measurable conditional
  Gaussian momentum, exact factorization of the diagonal SoftAbs joint
  density, and marginal position invariance under the generalized-leapfrog
  derivative, parity and exact-root contracts. These contracts must still
  be discharged for the actual SoftAbs Hamiltonian. This is not a dense
  eigensystem or certified position-dependent Gaussian RNG implementation.
- `Variational.ExpectedGradient`: mean-field and full-rank directional
  derivatives under the expected reparameterized objective, with explicit
  local domination and integrability; finite marginal averages unbiased.
- `SMC.RealResampling`: interval real-weight ancestor selection in batch
  with per-draw success and exact ideal marginal law. Joint independence,
  continuous propagation and the adaptive schedule remain separate.

## L3 and L4 boundaries

The four promoted scopes are finite real-weight MH, general finite HMC
path-error refinement, the conservative numerical NUTS reference, and
fixed-basis diagonal SoftAbs geometry (metric, solve and log determinant).
All four are conditional on certified inputs and successful numerical
refinement. The real categorical and real SMC resampling scopes are new.
No guarantee follows for a chain that silently discards unresolved draws,
feeds a rounded midpoint back into the state, or uses fresh randomness on
retry. The proof ledger does not certify totality of interval refinement.

The enclosing full algorithm families remain open where appropriate:
continuous stochastic-proposal MH, static HMC Gaussian realization and
rounded-state law, full dense SoftAbs RMHMC, optimization convergence and
Newton-CG, numerical expected VI gradient/stochastic convergence, and
continuous/adaptive SMC. NUTS and RMHMC also need adaptation and explicit
mixing analysis. No native L4 claim: actual Rust source correspondence,
compiler semantics, build identity and backend validation are not present.
The existing checked signed-64-bit subtraction is still a suitable first
native refinement target.

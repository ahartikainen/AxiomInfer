# Rounds 15–21: extend the existing L3 contracts

These are Lean-first scoped numerical reference results. The four broader family entries are intentionally not promoted merely because a bounded subalgorithm has been verified. No native L4 claim.

## Fresh checked modules

- `AxiomInfer.Variational.StochasticRun`
- `AxiomInfer.Variational.StochasticConvergence`
- `AxiomInfer.SMC.RealParticleRun`
- `AxiomInfer.MCMC.RMHMC.ApproximateSpectral`
- `AxiomInfer.MCMC.RMHMC.AutomaticRoot`
- `AxiomInfer.Optimization.SafeProgress`
- `AxiomInfer.MCMC.RMHMC.DenseForce`
- `AxiomInfer.MCMC.RMHMC.DenseConditional`

## Remaining family gates

### softabs_rmhmc
RMHMC family; scalar analytic SoftAbs, diagonal conditional momentum, dense orthogonal spectral solve/logdet, divided-difference tangent identity and generalized leapfrog contracts. General symmetric-matrix Frechet derivative through crossings, certified exact spectral witnesses and interval derivative/backward-error bounds. Local implicit generalized step certificates and rotated dense Gaussian refresh. Executable rational spectral candidate search and whole-Hessian residual certification. Normalized dense position-dependent Gaussian momentum and position-space invariance under exact integrator contracts. Certified algebraic force and velocity enclosure conditional on matrix derivative inputs. Automatic bounded root-plan search with checked reverse-domain inclusion.

Full family remains open: model force/Jacobian and metric inverse/derivative oracle discharge, existence of certifiable roots for arbitrary states, global branch selection and complete numerical transition law. A failed search is not an MH rejection.

### optimization
Optimization family; checked Armijo and bounded L-BFGS iteration, diagonal quadratic convergence, exact Cauchy-ray maximizer and trust-region acceptance certificate. Executable truncated Newton-CG with HVPs, quantitative accepted outer iteration and finite-run stationarity guarantee. Executable certified gradient fallback, quantified descent, preference combinator and clamped radius update.

General guaranteed progress for arbitrary admissible models, integrated adaptive trust-region driver and general L-BFGS convergence remain open; require model-specific smoothness and numerical oracle contracts.

### vi
VI family; ELBO identity, executable interval affine maps, full-rank and mean-field pathwise gradient enclosures, conditional expected gradient, unbiased averaging and variance identities. Executable stochastic parameter updates for both Gaussian parameterizations. Expected inexact ascent and weighted finite-horizon stationarity under explicit assumptions.

Full family remains open: model-specific domination, actual Gaussian source and numerical success almost everywhere, unconditional process convergence and approximation quality.

### smc
SMC family; finite-state multistage evidence expectation including real nonnegative potentials and extinction, exact rank resampling and real-weight marginal selection. Executable finite-state real-weight multistage population/evidence refinement and collapsed offspring product law.

Continuous/adaptive SMC, bootstrap filtering, adaptive schedules and variance/convergence remain open; finite reference assumes correct enclosures and ideal fresh independent uniform source, no guarantee every comparison resolves.

## Native L4 handoff

First candidate: `AxiomInfer.Numerics.checked_sub64_exact`. Verify actual Rust implementation for all signed-word inputs and bind the source/IR, compiler, artifact and checked correspondence evidence. No new Rust code is included.

## Validation

Scoped incremental audits only. Old source hashes are retained; rerun `lake build` and `python tools/audit_proofs.py` on a complete environment before making a fresh full-library claim. Independent Python tests are regression checks, not formal proofs.

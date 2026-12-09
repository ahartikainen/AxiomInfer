# Round 10 — continuous MH, Gaussian source, dense SoftAbs, stochastic gradients, SMC and trust regions

This round stays Lean-first. The level registry uses scoped mathematical and numerical guarantees, not production-sampler certification. Numerical success always means refinement of the same ideal input path, never conditioning on a successful numerical run and claiming the resulting distribution is exact.

## Continuous asymmetric MH

`ContinuousMetropolis.lean` constructs a proposal-density kernel against a common sigma-finite reference measure, then applies the pair-space swap Metropolis rule. The accepted forward and reverse fluxes agree, and the marginal position kernel preserves the normalized target. The executable state selection certifies the same forward/reverse density correction on a supplied candidate. Its successful result refines the ideal branch. General stochastic proposal realization is still an oracle; the result does not establish ergodicity or stationarity of a rounded numerical state process.

## Gaussian generation

`GaussianRejection.lean` proves that inverse-log uniform sampling produces a unit exponential, and an independent fair sign produces a symmetric Laplace law. A Laplace variate x is accepted with probability exp(-(|x|-1)^2/2). The accepted joint event has mass c times the normalized standard Gaussian measure, where c = sqrt(2*pi)*exp(-1/2)/2 (approximately 0.760173). The conditional ideal law on acceptance is therefore exactly Gaussian. No tail truncation or approximate density normalizer is needed. The numerical log-domain trial proves its branch and encloses the ideal result. The bounded retry runner distinguishes genuine rejection and exhaustion from unresolved arithmetic: ambiguity does not consume another random draw. Scaling by the square root of the variance has an exact Gaussian map law and interval implementation. The current proofs require ideal independent fair signs and continuous uniforms in (0,1]. They do not prove a finite-word PRNG, probability of numerical refinement termination, independence across coordinates, or the distribution of outputs conditioned on numerical success. No production performance claim is made for the rational reference.

## Dense SoftAbs

`DenseSpectral.lean` proves the inverse-product, determinant and solve identities using an exact orthogonal basis. The divided difference at coincident eigenvalues is the scalar derivative, including the zero limit. The spectral tangent identity holds algebraically for a differentiable spectral path; it is not a proof of the general Frechet derivative through eigenbasis crossings. The interval projection/solve/reconstruction and log determinant are certified given valid basis and eigenvalue enclosures. A certified eigensolver, basis-independent derivative, actual force oracle, implicit-root branch existence and complete RMHMC transition remain open.

## Variational estimator

`CertifiedEstimator.lean` implements the complete fixed-noise full-rank Gaussian pathwise gradient, respecting the triangular factor parameterization. It bounds the numerical error of the batch average before returning a rational midpoint. Differentiation under expectation and unbiasedness from Round 9 require the stated integrable local bounds and correct marginal draw laws. Pairwise independence and finite second moments give the variance-of-average identity, reducing to v/n for identical variances. Numerical tolerance and Monte Carlo error are distinct; a small numerical tolerance alone does not certify posterior approximation accuracy or convergence of ADVI.

## SMC extinction

`Extinction.lean` extends the abstract finite-state multistage evidence expectation to arbitrary nonnegative real potentials, including total extinction. On zero total weight, keep the current population as a bookkeeping convention and propagate zero unnormalized evidence. The choice of offspring law on extinction cannot alter unnormalized expectations. The executable zero/positive status check distinguishes provably extinct, provably positive and unresolved. The real-weight multistage law is an abstract independent offspring law, not yet a complete executable joint real-weight particle sampler. Fixed stages, nonempty population, correct initial projection and independent conditional offspring laws remain essential.

## Trust-region optimization

`TrustRegion.lean` proves the exact Cauchy-ray maximizer on a certified feasible interval, including negative curvature. It checks trust-region feasibility and actual/predicted improvement for bounded candidate searches, using multiplication rather than division by an uncertain predicted decrease. A successful candidate guarantees strict decrease in the real objective under valid enclosures. This can guard a future Newton-CG implementation; the truncated CG solver, sufficient-decrease rate and full convergence remain open.

## Verification level changes

- General density MH and pathwise VI estimation are promoted to conditional L3 within the stated numerical scopes.
- Gaussian rejection, dense SoftAbs metric arithmetic and trust-region candidate certification are added as scoped L3 entries.
- The full static HMC and RMHMC integrator entries remain L1; optimization, VI, SMC and SoftAbs RMHMC family entries remain L0 with supporting proved components.
- No native L4 claim: native correspondence and actual AxiomAD/FloatSpec integration remain separate obligations.

Run `python tools/audit_proofs.py` to compile the entire locked Lean library, inspect every registered theorem's axiom dependencies and run executable guards. Run `python -m unittest discover -s tests -v` for independent formula regression tests. Source inventory is intentionally marked authored-unchecked until the actual audit evidence is generated for the corresponding hashes.

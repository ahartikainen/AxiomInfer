# Algorithm contracts and priorities

All target measures specify a state space, support, base measure, nonnegative
normalizable density and a convention for invalid model evaluations. An
unnormalized log density is valid only where its real-valued derivative contract
holds; support violations need explicit extended-real / result semantics.
A posterior over constrained parameters is transformed to unconstrained
coordinates with the correct log absolute Jacobian. Optimization must separately
specify whether it seeks a mode in original or transformed coordinates.

## 1. Euclidean HMC

Fixed SPD mass M, velocity M^-1 p, Hamiltonian H(q,p) = -log pi(q) +
0.5 p^T M^-1 p. Refresh p ~ N(0,M); use L leapfrog steps with step epsilon:

1. p <- p + epsilon/2 * grad log pi(q).
2. q <- q + epsilon * M^-1 p.
3. p <- p + epsilon/2 * grad log pi(q).
4. After L steps, flip momentum and accept if log(u) <= min(0,H_old-H_new).
   Otherwise retain original position; explicitly specify persistent versus
   refreshed momentum. For L fixed, draw L or epsilon only independently of
   the current state (or use a proven state-dependent correction).

### Checked exact mathematical core

`MCMC/HMC/Volume.lean` proves that measurable kicks and drifts are
product-measure-preserving shears; their composition and momentum flip preserve
Lebesgue measure. Together with `trajectory_involutive` in `Specification.lean`,
this verifies the actual fixed-length exact proposal for measurable gradient and
velocity, with odd velocity. `Probability/InvolutiveMH.lean` constructs a genuine
Mathlib move-or-hold Markov kernel, proves detailed balance including the
rejected moves, and proves invariance for finite pointwise density weights.
This covers deterministic volume-preserving involutions, not general stochastic MH.

`MCMC/HMC/Kernel.lean` connects these results to the Hamiltonian, proving the
probability-domain/log-domain acceptance identity (positive scale), joint
Boltzmann factorization, momentum refresh, marginal position detailed balance,
and target invariance for the actual `hmcKernel`. Premises: finite-valued
measurable log density, measurable gradient and velocity, odd velocity,
nonnegative position scale, and normalized target and kinetic laws. Correct
AD gradients are required for the intended Hamiltonian dynamics/efficiency, but
not for volume preservation or the Metropolis correction. No claim of mixing
is implied, even for zero steps. SPD mass, normalization, identification and
realization of the Gaussian momentum law still need separate proofs. The exact
result does not certify the floating-point proposal or the RNG implementation.

`MCMC/HMC/Cached.lean` proves exact trajectory equivalence and preserved cache
validity. The logical count is L new half-kick oracle evaluations with a valid
initial cache, L+1 including initialization (even if L=0). This is an explicit
cost model, not an observed native call count. AxiomAD tape reuse and invalidation
must refine this state contract.

Next: symplecticity, energy/local/global integration error under smoothness
assumptions, then warmup-only dual averaging and windowed diagonal/dense mass
estimates. Freeze parameters before collecting stationary-kernel draws; conditional
invariance of a frozen kernel alone does not establish convergence from the
adapted starting state. Ergodicity and mixing bounds need target-specific assumptions.

## 2. Dynamic multinomial NUTS

Choose multinomial dynamic NUTS, not a random trajectory length called NUTS.
The algorithm needs a precise selected variant (including its initial state,
progressive versus final selection, divergence rejection, subtree eligibility and
cross-subtree stopping rule). The current module only specifies local tree
summary, generalized U-turn predicate and weighted merge identities.

Planned state: left/right phase points, candidate, log total eligible mass,
momentum sum, leapfrog count, tree depth, divergence and termination status,
step-size/mass adaptation diagnostics. Build signed leapfrog subtrees in random
directions; sample among eligible states with weights exp(-H). Use stable
log-sum-exp in native code; handle empty/zero mass explicitly. Check generalized
U-turn criterion and required cross-subtree tests, not merely final endpoints.
A maximum depth/step budget must itself be part of the proof of valid trajectory
selection. Formalize the joint law over direction choices, tree construction,
validity and candidate; establish reversibility or invariance with the actual
stopping rule. Do not copy the finite merge lemma as a proof of dynamic NUTS.

Proof references: Hoffman & Gelman (2014), Betancourt (2017), progressive
multinomial dynamic HMC variants. Pin the exact algorithm and differences from
nuts-rs in a subsequent proof round.

## 3. SoftAbs RMHMC

For U(q)=-log pi(q), Hessian H_U(q) = Q diag(lambda) Q^T, define
G(q)=Q diag(s_alpha(lambda)) Q^T, s_alpha(lambda)=lambda*coth(alpha*lambda),
s_alpha(0)=1/alpha, alpha>0. Initial scripts cover positivity of the scalar map
and diagonal quadratic form. Prove the zero limit, evenness, differentiability,
positive definiteness after orthogonal similarity and spectral derivative
formulas (including repeated and clustered eigenvalues). The exact exp formula
is not the floating-point implementation; use stable small-argument series and
large-argument branches, and prove each approximation/error bound.

H(q,p)=U(q)+0.5 log det G(q)+0.5 p^T G(q)^-1 p. Momentum refresh depends on q.
Generalized leapfrog (implicit half-momentum and implicit position step):

p_half = p - eps/2 * d_q H(q,p_half)
q_next = q + eps/2 * [d_p H(q,p_half) + d_p H(q_next,p_half)]
p_next = p_half - eps/2 * d_q H(q_next,p_half)

Specify a unique branch of the implicit solution. Prove conditions for existence,
uniqueness, exact inverse, volume preservation (or Jacobian correction for a
different integrator), and target-invariant MH transition. Approximate nonlinear
solves do not inherit exact reversibility from this ideal equation. Establish
residual-to-solution error, failure policy, and a justified numerical transition.
A reverse check alone is not a stationarity proof. Never silently reject all
ambiguous computations if that changes forward/reverse probabilities. SoftAbs
requires Hessian and derivative of Hessian, often third-order contractions;
AxiomAD's Hessian-vector support alone does not satisfy all requirements.

## 4. Optimization

Minimization interface, explicit objective and derivative; MAP uses negative log
density with declared coordinate convention. Initial priorities:

- Gradient descent + Armijo backtracking: prove accepted decrease, sufficient
  decrease existence for a smooth objective and negative directional derivative,
  bounded search/failure semantics, convergence under appropriate assumptions.
- L-BFGS: two-loop recursion with memory m, curvature s^T y>0, skipped/damped
  updates defined precisely, positive definite inverse approximation, descent,
  line-search and convergence contracts. O(dm) storage and work per two-loop pass.
- Trust-region Newton-CG: Hessian-vector oracle, negative curvature, truncated CG,
  radius/ratio update, predicted reduction and convergence to stationarity.

Current proofs are scalar descent/curvature building blocks, not these full
algorithms. Distinguish stationary point, local and global optimality.

## 5. Variational inference

Mean-field and full-rank Gaussian in unconstrained space. Reparameterize
z = mu + diag(sigma) eps or mu + L eps, eps ~ N(0,I). Use a positive diagonal
parameterization (e.g. exp/log or softplus with correct derivatives). Prove
pushforward density, entropy/log-Jacobian, ELBO/KL identity and conditions for
interchanging expectation and differentiation. Specify stochastic-gradient
estimator, minibatching and adaptation separately; convergence to a stationary
ELBO is not accuracy of posterior. Return approximate draws, variational
parameters, ELBO and diagnostic history. No MCMC detailed balance requirement.
Current finite ELBO identity is algebraic; Gaussian VI proofs remain open.

## 6. SMC

Annealed SMC: pi_t proportional to p0^(1-beta_t) * target^beta_t, 0=beta_0 < ...
< beta_T=1, with consistent support and known/samplable base. Update weights by
the incremental density ratio, normalize, optionally resample, rejuvenate with a
kernel invariant for pi_t. Track log normalizing-constant estimate and ancestry.
Prove correct conditional offspring expectations, then Feynman-Kac identities,
normalizing-constant estimator properties and convergence under appropriate
assumptions. Fixed schedule first; adaptive ESS temperature selection requires
its own proof. Degenerate/all-zero weights are explicit failures.

Bootstrap filter: specify initial, transition, observation distributions; weight
by likelihood and perform selected resampling. Multinomial first, then systematic
or stratified with separate proofs. Particles are not independent after resampling.
Use snapshots, barrier and explicit ancestry gather for parallel resampling.

## 7. Efficiency and validation

Prove counts and bounds (gradient evaluations, tree depth, storage, solver
iterations) for exact reference and refinements. Prove geometric properties,
ergodicity, spectral or mixing bounds only for stated target families. Benchmark
ESS/s and accuracy empirically; there is no universal fastest sampler. See
`benchmarks/plan.md` for baseline, targets and diagnostics.

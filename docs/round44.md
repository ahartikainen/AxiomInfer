# Round 44: zero-crossing SoftAbs and coupled polynomial derivatives

Baseline: Round 43, commit `5138e7e980c2aa54768e371689c21dddc71b6888`, tree `34dff4b72c992fd9f2f310c017a07da2baccf103`.

## Removable singularity

Define z = 2 alpha lambda, E(z) = (exp(z)-1)/z, with E(0)=1,
and D(z) = (z exp(z)-exp(z)+1)/z^2, with D(0)=1/2.
The checked Lagrange and Cauchy mean value identities give
E(z) = exp(z*t) and D(z) = exp(z*s)/2 for possibly different
s,t in [0,1]. Consequently one exponential box over the hull of the
z interval with zero encloses E and twice D; no division by a curvature
interval or uncertain exp(z)-1 is required. The exact SoftAbs value is
(exp(z)+1)/(2 alpha E(z)); its actual scalar derivative is
(exp(z) E(z)-(exp(z)+1) D(z))/E(z)^2, including at z=0.

`ZeroMetricBox` checks strictly positive denominator enclosures and a
positive returned mass. `robustScalarMetricBox` retains the signed branch
when it certifies and uses the nonsingular evaluator otherwise. It is not
a universal termination or precision-width theorem. The hull-based
bound can be conservative, especially on wide input intervals. The old
signed-only `scalarMetricBox` is intentionally unchanged.

The existing `polynomialPhaseBox` now uses `robustScalarMetricBox`.
The same phase, energy, implicit Jacobian and local-step interfaces can
therefore certify curvature boxes crossing zero. The mathematical force,
velocity and local exact step are unchanged. Candidate root regions and
budgets remain caller-supplied. All proofs in `PolynomialHamiltonian`
and its dependent `PolynomialOracles` module were recompiled and audited
rather than assuming unchanged source alone establishes dependency validity.

## Coupled polynomial model

`CoupledPolynomial` introduces a rational multivariate expression tree
with indexed variables and arbitrary products. Structural symbolic
partial differentiation is proved to equal the actual Frechet derivative
of evaluation. The dense Hessian of the potential is symmetric and has
an explicit Hermitian matrix certificate. The log-density gradient is
the negative potential gradient, and its Hessian-vector product is
minus the potential Hessian applied to the vector. The derivative of the
entire potential Hessian is a continuous linear map whose entries are
the third partials contracted with a direction.

`coupledDerivativeBox`, `coupledHessianVectorBox` and
`coupledHessianRateBox` enclose the corresponding exact quantities at
all real inputs contained in the supplied rational boxes. These use
rational arithmetic and outward dyadic rounding for the contractions.
The input expression need not be separable or quadratic. There is no
claim that an arbitrary polynomial defines a normalizable density.
This is scoped L3 for the derivative oracle, not the complete dense
RMHMC sampler. Spectral certificates, matrix-function derivatives,
force, velocity, implicit coupled steps and momentum/guarded trajectory
integration still need a model-specific bridge. General AD, global
branch coverage, unconditional numerical resolution, native Rust and
hardware correspondence remain open.

## Validation

Two new Lean modules, 25 new theorem declarations, and 33 new executable
Lean regression guards. The 22 previous declarations in the modified
Hamiltonian module and its dependent oracle module are freshly audited.
The 21 Round 43 guards are re-run against the updated implementation.
All 110 Python regression tests pass. Lean 4.36.0 and the pinned Mathlib
revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are retained.
174 of the 175 previous Lean source files are unchanged. Only the
Hamiltonian module changes; its downstream oracle module is rebuilt.
Other theorem audit records are retained, not freshly replayed. A full
clean Lake build and complete smoke suite remain outstanding. Style and
deprecation warnings may remain.

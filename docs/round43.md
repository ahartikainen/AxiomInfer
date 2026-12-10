# Round 43: model-derived polynomial RMHMC enclosures

Baseline: Round 42, commit `16e0e51bd9304bee7baeb8a809bd2acc79efcddc`, tree `b3bd10d2615192ccefc001c9f878292be73cf233`.

## Checked additions

- `MCMC.RMHMC.PolynomialModel` (6 theorem declarations).
- `MCMC.RMHMC.ScalarMetricBox` (4 theorem declarations).
- `MCMC.RMHMC.PolynomialHamiltonian` (10 theorem declarations).
- `MCMC.RMHMC.PolynomialOracles` (12 theorem declarations).

A rational expression tree represents each coordinate potential. Evaluation,
symbolic differentiation and exact rational interval evaluation all use the
same tree. For U(q) = sum_i U_i(q_i), the log density is -U. Its gradient
and Hessian-vector product are checked against actual Frechet derivatives;
the potential Hessian is exactly diagonal, not an approximation.

SoftAbs is evaluated using exp(-2 alpha |lambda|) on a sign-certified box,
with reflection for negative curvature and the exact analytic extension at
zero. The metric slope and value are enclosed together. Uncertified zero
crossings and invalid budgets return none. The resulting interval mass,
reciprocal, slope and polynomial derivatives give force, velocity, mixed
Hamiltonian derivative and energy bounds. The mathematical energy is the
same energy used by the diagonal SoftAbs model in the existing library.

The vector-level wrapper assembles the actual implicit kick and drift
Jacobians from the mixed derivative. Off-diagonal entries are exactly zero.
The candidate search invokes the existing contraction and whole-box image
checks, then Picard enclosure propagation. Each successful root certificate
proves a unique fixed point in its local domain, and the complete local
step encloses the output of an exact generalized leapfrog step. The caller
supplies candidate regions, not unchecked force or Jacobian certificates.
The local step does not by itself establish the reversible branch policy
or invariant Markov kernel for arbitrary polynomial models.

## Scoped L3 and remaining limits

Only separable rational-polynomial negative log densities; no arbitrary dense Hessian or general AD interface. Positive alpha and successful interval evaluations are required. Curvature boxes touching or crossing zero are unresolved except for the exact zero point. No universal precision or width bound, unconditional certificate existence, or normalization of arbitrary polynomial targets is claimed. No native implementation or correspondence is claimed. Candidate local root regions and numerical budgets are supplied. Successful root plans certify uniqueness within the selected domains and enclose a local exact step. No global root uniqueness, fixed reversible branch selection, complete guarded trajectory or momentum-refresh instantiation for this model is claimed. Those remain separate from this local-step scope.

## Validation

All 4 new modules compiled with Lean 4.36.0 and pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 32 new theorems passed the scoped axiom audit.
All 171 previous Lean module source hashes and dependency locks are unchanged.
All 21 new executable guards passed using targeted imports, and all 110
Python regression tests passed (unchanged suite). Previous audits are retained
rather than freshly replayed. A full clean Lake rebuild remains outstanding;
style/deprecation warnings may remain.

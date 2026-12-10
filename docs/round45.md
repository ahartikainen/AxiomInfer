# Round 45: dense SoftAbs Hamiltonian boxes

## Scope

Coupled rational polynomial dense SoftAbs Hamiltonian boxes: collision-safe divided differences; orthogonal rational candidate checked over the entire Hessian box; eigenvalue coverage, backward-error metric, inverse and logdet; actual metric coordinate derivatives, force formula, velocity and energy from the original symbolic model.

The input is a rational polynomial expression, rational position and
momentum boxes, a positive rational alpha, rational rotation proposals
and explicit finite budgets. The rotations produce an exactly orthogonal
rational candidate; its residual is bounded across the entire Hessian
box, not only its midpoint. For d coordinates and an entrywise residual
bound delta, every true eigenvalue lies within d^3 delta of some candidate
value. This is coverage, not a certified pairing or multiplicity match.
The point spectral mass evaluation uses certified scalar interval values
with a coarse fallback, and the dense metric enclosure adds a d^4 delta
entrywise backward error bound. No approximate eigenbasis is asserted
to be the true one.

For separated intervals the divided difference uses an interval quotient.
For overlapping intervals it uses a scalar derivative enclosure on their
hull, justified by the mean value theorem including coincident points.
The nonsingular zero-crossing scalar evaluator is used when possible;
[-1,1] is a proven slope fallback. The actual metric derivative along a
coordinate path is basis independent by derivative uniqueness. When the
whole-box spectral residual is exactly zero the refined spectral
coefficient boxes enclose that derivative; otherwise the conservative
basis-independent bound is used. This is not a convergent bound on the
derivative of an approximate eigenbasis.

The metric, inverse, coordinate derivatives, log determinant, force
formula, momentum velocity and energy all derive from the same model
and exact rational interval calculations. Positive determinant tests and
finite evaluation budgets may fail explicitly rather than fabricate an
answer. Positive alpha and successful determinant/logarithm certification required. Rational rotation list and finite budgets supplied; no general eigensolver convergence. Exact residual zero permits refined derivative coefficients; nonzero residual uses a conservative basis-independent bound. No dense implicit root Jacobian, local step, complete guarded trajectory, momentum refresh, unconditional resolution, normalization or native correspondence is established. The position and momentum derivative identification for the full model-specific Hamiltonian is not independently re-established in this increment; enclosure is of the stated algebraic formulas.

## Validation

3 new Lean modules, 25 new kernel-checked declarations,
33 new executable guards (targeted standalone modules) and all
110 Python tests passed. No unexpected axioms. All 177 previous module
hashes and the dependency locks match Round 44. Previous audits are
retained, not freshly replayed. A full clean Lake build and complete
combined smoke suite remain outstanding. Style and deprecation warnings
may remain. This is a new scoped L3 claim, not a promotion of the broad
RMHMC family or a native L4 claim.

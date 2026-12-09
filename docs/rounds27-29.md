# Rounds 27-29: matrix calculus, automatic trajectories, precision progress

The 52 reviewed scopes are unchanged. These rounds strengthen existing conditional L3 references; four broad family entries remain below L3. No Rust or native L4 claims.

## Round 27

`MatrixCalculus` proves the determinant derivative by multilinearity of the rows, including at a singular matrix. The trace form of Jacobi's identity requires a nonsingular matrix. A positive determinant gives the real log-determinant derivative. Entrywise differentiability of the adjugate and the inverse is established before deriving the inverse derivative using the product with the original matrix. All formulas are for actual matrix operations on differentiable paths.

## Round 28

`HamiltonianCalculus` composes the prior basis-independent spectral derivative with a differentiable symmetric Hessian path. It proves positive determinant and symmetry, then differentiates the actual log-determinant and quadratic kinetic terms; the momentum is held fixed along the position path. The dense force is even and velocity odd in momentum. `ImplicitJacobian` derives momentum-line kick and position-line drift derivatives, and their executable rational interval evaluations. These particular derivatives need only directional first derivatives of the metric, not its second derivatives. Whole-domain enclosure contracts are still needed: a coordinate formula is not a proof of an arbitrary model oracle's differentiability and validity on a box.

`AutomaticTrajectory` composes bounded local contraction-plan searches with both exact implicit roots and the entire interval generalized-leapfrog MH transition. Its refinement assumes the existing globally unique `ImplicitOps` reference and sound force, velocity, energy and whole-domain Jacobian oracles. It does not derive global uniqueness from a local certificate or establish global branch-selection/volume laws. Failed search is unresolved, not a rejected proposal. No general finite-precision stationarity or guaranteed certificate discovery claim.

## Round 29

`SafeguardedLBFGS` checks quantitative decrease of the actual fast L-BFGS candidate, or uses exact rational dot-product interval sums to certify a gradient rescue and reset history. Under the smoothness upper model, valid enclosures, and positive rate at most rescueStep/16, accepted steps satisfy sufficient decrease and the existing finite-horizon stationarity budget. `PrecisionProgress` proves that as both endpoints converge to the true gradient, a nonzero gradient eventually passes the rescue certificate, including zero components. With positive stationarity tolerance, zero gradients eventually certify stationarity; sufficiently long finite prefixes of an arbitrarily tightening precision sequence resolve the safeguarded attempt. This does not imply a known prefix bound, fixed hardware precision sufficiency, unmodified L-BFGS convergence, or unconditional progress of every numerical oracle.

## Verification

Run `python tools/audit_proofs.py` for a fresh full build, theorem axiom audit and smoke tests, and `python -m unittest discover -s tests -v` for independent checks. The delivered scoped audit checks the new modules and their theorem dependencies, and retains earlier evidence under matching source and lock hashes. `tools/audit_retained_evidence.py` checks evidence consistency, not a fresh kernel replay. The allowed axioms are propext, Classical.choice and Quot.sound. No native L4 evidence.

# Round 46: Dense SoftAbs derivative refinement

Residual-aware true spectral hull, centered Frechet derivative enclosure and sound non-widening intersection. Actual model-specific position and momentum derivatives of the Hamiltonian and full Frechet differentiability of the metric. Model-derived whole-region kick and drift Jacobian contracts and refined force and velocity oracles.

The true spectrum is covered by the candidate hull enlarged by the checked entrywise residual times d^3. If all true scalar divided differences lie in [c-r,c+r], then the entrywise max norm of the spectral differential minus c times the input perturbation is bounded by d^4 r times the entrywise max norm of that perturbation. Intersection with the previous certified coarse interval never widens it. This does not assume approximate eigenvectors are exact.

## Scope and limitations

The residual-aware bound uses a common scalar divided-difference interval on the true spectral hull. It is not a general eigenvector perturbation estimate and need not narrow when the spectrum is wide. Positive alpha and successful determinant/logarithm certification required. Rational rotation list and finite budgets supplied; no general eigensolver convergence. No complete coupled local step, guarded trajectory, momentum refresh, unconditional resolution, normalization or native correspondence is established. The broad family remains L0; no new native L4 claim. Existing L3 scope is strengthened, not duplicated.

## Validation

26 new theorem declarations compiled and audited in Lean 4.36.0; 20 new focused executable guards passed. 110 Python regression tests passed. The previous 180 Lean module source hashes and dependency locks match Round 45. Previous audits and guards are retained records, not freshly replayed. Full clean Lake rebuild not performed.

# Round 30: locally guarded dense RMHMC

This round supplies an alternative to the older globally unique implicit-root reference. It does not declare the entire SoftAbs RMHMC family L3. No Rust code or native L4 claim.

## Exact guard and selected local branches

For a measurable proposal P and measurable domain A, define the round-trip set S by x in A, P(x) in A, and P(P(x))=x. The proposal T equals P on S and identity elsewhere. S is preserved by P. T is a measurable involution. If P has unit absolute determinant for its derivative within S, the restricted change-of-variables theorem proves volume preservation there; the complement is unchanged. Involutive MH therefore preserves the Boltzmann measure, and a normalized position-dependent conditional momentum refresh preserves the target position measure.

`ImplicitChart` proves residual invertibility from a strict contraction derivative and applies the implicit function theorem. `LocalDifferential` applies the result to the actual two implicit generalized-leapfrog equations, proving local strict differentiability and the symplectic derivative from the actual symmetric Hamiltonian blocks. `StableBranch` requires fixed uniqueness regions, interior selected roots, existence and uniqueness within those regions on a measurable admitted set, and the relevant strict derivative and contraction contracts. Local charts agree with those selected roots by uniqueness. Compose a fixed number of steps, with all pre-step states in the admitted set, and apply momentum reversal. The absolute determinant is one on that trajectory domain; the round-trip guard then proves measure preservation and invariance. Global implicit-root uniqueness and global differentiability of the selector are not needed.

## Numerical reference

`GuardedNumerical` checks image and Jacobian enclosures on fixed root regions and encloses the same selected roots by interval Picard iteration. The fixed regions do not depend on the arithmetic precision. Force evenness and velocity oddness imply that the original roots solve the momentum-reversed equations. Exact reverse-domain inclusion identifies those roots with the reverse selected roots. This is not a floating-point equality test or a tolerance on a reverse residual.

`GuardedRun` composes that proof for fixed-length trajectories and the original uniform log-Metropolis draw. `GuardExclusion` permits a mathematically certified hold if a forward/reverse pre-step state is provably excluded or a round-trip endpoint is provably separated. Failure of an image, Jacobian or interval test is not a mathematical exclusion. Every unresolved numerical path returns `none`.

`GuardedRefresh` uses the existing capped independent Gaussian trial source, coordinate variance scaling and orthogonal rotation. The success mass is independent of position, even though the dense metric depends on position. Genuine exhaustion gives the state-independent lazy kernel. The interval implementation retains the same original draw and returns unresolved if numerical certification fails.

## Remaining obligations

The new proofs use sound model, force, velocity, strict derivative block, energy, spectral and domain-classification contracts, and a fixed mathematical branch policy. They do not construct these contracts for every AxiomAD model, prove that a suitable admitted region exists or is large, certify an arbitrary adaptive choice of root regions, or prove that every guard or numerical comparison eventually resolves. Even a measure-preserving identity kernel is invariant; invariance is not a mixing or ergodicity guarantee. The executable references enclose ideal states on success; substituting rounded midpoints or discarding unresolved draws need not preserve the target. Efficient factorization and native FP32/64/128 correspondence are separate work. The previous global-root reference remains available as an alternative, not a requirement of the new guarded kernel.

## Validation

Run `python tools/audit_proofs.py` for the fresh full build, theorem axiom audit and all Lean smoke tests. Run `python -m unittest discover -s tests -v` for independent checks. The delivered scoped audit checks new theorem declarations against pinned Lean/Mathlib and the retained dependency cache. `tools/audit_retained_evidence.py` checks archived evidence and current source/lockfile hashes, not a fresh full kernel replay.

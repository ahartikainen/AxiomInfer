# Round 8: conservative dynamic NUTS and generalized RMHMC

## Exact NUTS reference

For maximum depth D, take a uniform offset i in a window of 2^D signed leapfrog
positions. Recover the anchor by applying the inverse i-step map to the current
phase state. All node tests are evaluated relative to that anchor, independent
of the distinguished root. A node is admissible only if both children and its
own generalized U-turn test are admissible. Starting from a leaf, grow to its
parent until the first invalid parent or the depth bound. Retain the last
admissible block, and choose a leaf with Boltzmann weight. Repeated phase states
are counted by their leaf multiplicities. Every member of a selected block
selects the same block upon rerooting. The proof pairs the forward and reverse
uniform offsets using measure-preserving leapfrog shifts. The position kernel
refreshes independent normalized diagonal Gaussian momentum and projects away
momentum; its detailed balance is proved against the normalized target.

This is a deliberately conservative dynamic multinomial NUTS reference, not
Stan's or nuts-rs' optimized progressive selection. A failed expansion is
entirely discarded. The reference does not yet cache trajectory endpoints or
incremental momentum sums. Root-independent divergence/energy policies,
optimized tree construction, adaptation, continuous random realization,
finite-point perturbation and mixing remain open. Certified stopping uses
interval dot products; uncertain predicates return none. Integer-weight
selection is exact given a uniform rank, not a certificate for rounded real
Boltzmann weights.

## Generalized RMHMC

Differentiate the actual implicit half-momentum and position equations. With
symmetric pure Hessian blocks and adjoint mixed blocks at both endpoints, the
tangent equations preserve the canonical symplectic bilinear form. Applying
the determinant identity for a skew-symmetric matrix and its Pfaffian proves
orientation-preserving determinant one. The finite-dimensional change-of-
variables theorem then yields volume preservation under the exact global
inverse and differentiability hypotheses. Momentum parity and the involutive
Metropolis theorem give one-step phase-space invariance.

These are conditional theorems about the generalized integrator, not a proof
that an arbitrary SoftAbs model meets the exact global-root hypotheses. The
local contraction theorem supplies existence/uniqueness only within a
certified nonempty complete forward-invariant subset, and a residual bound
within that subset. Establishing reversible branch selection on actual local
domains (including failed solves) is a separate obligation. The executable
interval trajectory supports repeated generalized steps and certified MH
branch selection, conditional on root/force/energy enclosure oracles. An
unresolved evaluation yields none rather than silent rejection. It does not
establish stationarity of rounded point-valued transitions.

Scalar SoftAbs differentiation is proved away from zero. The diagonal metric
uses the same positive SoftAbs eigenvalues for covariance, inverse-mass solve,
and log determinant, and has normalized per-position Gaussian momentum and
an even Hamiltonian. This is the exact SoftAbs metric for a Hessian diagonal
in a fixed basis. General eigensystem differentiation, repeated eigenvalues,
the removable singularity at zero, joint density factorization and marginal
refresh, actual AxiomAD higher derivatives and certified nonlinear root
oracles remain open.

## Verification scope

L1: exact conservative NUTS and generalized phase-space RMHMC under their
stated contracts; diagonal metric algebra and scalar nonzero derivative.
L3: conditional certified stopping/selection, local root residual certificate,
and repeated interval generalized-step/transition enclosures. No entire
floating-point NUTS or SoftAbs RMHMC implementation is promoted to L3. No Rust
or native L4 is introduced. Proof counts do not measure completeness.

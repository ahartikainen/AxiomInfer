# Round 63 — model-bound dense SoftAbs provider

The supplied Round 62 Actions archive (run 48721593868, attempt 1) is
retained unchanged. `python -m tools.retain_provider_audit` validates the
archive inventory, toolchain revisions, provider and dependency source
hashes, audit source, audit logs and successful result records. It is a
consistency check of user-supplied evidence, not a signed GitHub attestation.
The original Round 62 reference registry is unchanged.

## Reference extension

`AxIRMProvider.Hessian` reconstructs the negative log-density Hessian from
unit-direction HVPs of the same model-bound provider. `AxIRMProvider.Metric`
adds a higher-order derivative interface (symmetric Hessian and correct
third-derivative coordinate matrices), derives a single SoftAbs metric and
uses that metric for inverse, log determinant, position and momentum
Hamiltonian derivatives. The negative Hessian is intentional: it is the
Hessian of the potential, not of log density.

`AxIRMProvider.Interval` requires whole-box primal, gradient, negative
Hessian and third-derivative enclosures. It calls the existing checked
spectral residual and inverse/logdet implementations, then encloses force,
velocity and energy consistently. The candidate basis is merely a guess;
a failed numerical check or provider call propagates `none`. The resulting
box oracles feed the actual certified local generalized-leapfrog step.
This step still requires valid root plans for the true model's kick and
drift maps. It does not assert global contraction or arbitrary branch
selection, and failure is not treated as a valid Metropolis rejection.

## Verification

`AxiomInfer RMHMC provider audit` is a no-input workflow. It checks the retained
HMC evidence, rechecks the necessary HMC provider dependency closure,
builds the required RMHMC core modules, compiles the new extension, audits
all its theorem axioms, and evaluates the rational smoke tests. The
artifact includes diagnostic logs on failure. The original proof-bank
context and 277 accepted exploratory records are unchanged.

The Hessian module passed a targeted local kernel and axiom audit (five
theorems). The larger dense spectral dependency build was interrupted due
to the local memory/time budget; the other 15 theorem candidates and the
new rational smoke tests require Actions verification. The extension as a
whole is staged pending its joint kernel audit. It does not
promote any native L4 gate. Explicit remaining obligations include real
AxiomAD backend binding, whole-box AD and third-derivative evaluation,
certified Jacobian blocks for automatic root plans, uniform branch
selection and reversibility/volume, energy/acceptance resolution,
model-specific end-to-end trajectories, and Rust source/IR refinement.

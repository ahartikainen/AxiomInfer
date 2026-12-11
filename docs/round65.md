# Round 65 — automatic model-bound RMHMC root plans

The supplied Round 64 audit (commit `ac8617b6414130366937c0cb43b40fe70f2c9844`,
run `48820470993`, attempt 1) reports `rm_provider_reference_kernel_checked`.
The archived registry, all four RM provider modules, three HMC provider
modules, five integrated dependencies, smoke and axiom logs, and pinned
Lean/Mathlib revisions were checked for consistency against the reconstructed
Round 64 sources. The archive and a source-bound receipt are retained. This
is supplied evidence, not a cryptographically signed Actions attestation.

The opt-in `AxIRootProvider` extension builds candidate regions by expanding
the input position or momentum with a finite list of nonnegative radii. It
evaluates the whole-region image and Jacobian, computes the maximum absolute
Jacobian row sum in rational arithmetic, and uses the existing contraction
and Picard checks. A failed candidate or failed bounded Picard evaluation
tries the next radius. Exhaustion returns `none`.

`RMRootConfig` uses the existing model-bound interval provider; its `Valid`
contract binds the evaluation to the same exact SoftAbs model and parameter.
Both root Jacobians use an inverse metric and metric partials enclosed from
that provider, not an externally supplied root Jacobian. The kick derivative
uses the existing dense momentum calculus. The drift derivative additionally
requires full Frechet differentiability of the exact metric, which is not a
consequence of the coordinate derivatives alone. A successful step is
intended to enclose a local exact generalized leapfrog step; local roots are
unique in their respective certified regions only.

The extension is staged separately so the verified 277-problem bank and the
prior provider registries remain unchanged. The new zero-input **AxiomInfer RMHMC
automatic root audit** workflow rebuilds the previous provider closure,
then checks all new modules and their axioms and executable smoke tests.
It uploads one report ZIP including the nested dependency audit. No native
L4 scope is promoted. The radius search does not by itself establish global
root uniqueness, reversibility of a branch-selection policy, or detailed
balance. Whole-trajectory branch matching, guarded transition refinement,
a native AxiomAD provider and native Rust source/execution refinement remain open.

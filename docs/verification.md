# Proof and implementation correspondence policy

Statuses are not inferred from presence of a theorem file. `authored_unchecked`
means a proof script exists but has not passed the Lean kernel in this checkout.
`verification/obligations.json` lists unfinished work. A declaration using a
contract premise establishes a conditional theorem only; the premise needs
independent evidence from the implementation. A passing build is not sufficient
to establish native or numerical correctness.

Proposed levels (align with AxiomAD before promoting status):

- L0: precise reference specification and obligation registry.
- L1: checked mathematical proof for the actual algorithm, including stated assumptions.
- L2: executable Lean reference and checked refinement to the mathematical spec.
- L3: checked numerical error and finite-precision transition guarantees under stated bounds.
- L4: native source/IR/execution refinement, checked for actual algorithm/backend,
  including transitive AD, RNG, numeric and concurrency evidence.

Record theorem, source file, hypotheses, dependency and toolchain revisions,
algorithm revision, exact native source and extraction hashes, build flags,
backend features, trusted compiler/hardware assumptions, axiom audit and proof
checker evidence. A modification to a linked source, specification or dependency
invalidates that evidence until rechecked. Do not represent a source hash as a
proof of correspondence. Plan to reuse AxiomAD's extraction and audit work;
Charon/Aeneas and FloatSpec are not added as unverified dependencies. Rust float
operations, GPU kernels and unsafe/FFI boundaries require explicit refinement.

`tools/audit_proofs.py` runs the Lean build and audits every registered top-level
theorem with `#print axioms`; it checks the inventory and source hashes and rejects
unexpected axioms, including `sorryAx`. Standard Lean foundations (`propext`,
`Classical.choice`, `Quot.sound`) are the explicit allowlist. It records the actual
revision, toolchain, manifest hash, file hashes, per-theorem axioms and result.
This audit is not a complete proof of soundness of Lean, imported libraries,
compiler or hardware. Check properties and assumptions, not only theorem count.

The exact-real HMC kernel now has a checked conditional L1 result: volume
preservation, reversible phase-space and marginal position kernels and invariance
of the normalized target. The stated momentum law must be normalized; Gaussian
normalization, correct AD, RNG realization, convergence, finite-precision and
native refinements are not discharged. This is not a released or fully verified
HMC sampler. Dynamic NUTS and SoftAbs RMHMC still have open algorithm-level
obligations. Independent tests check formula examples; they do not discharge
proof obligations. The registry tracks scoped partial and exact results separately
from remaining work; audit status must come from the actual checked revision.

## Round 4: scoped numerical L3 and expanded exact mathematics

`verification/levels.json` records reviewed, scoped L0-L3 claims with their
precise limitations and required theorem identifiers. The audit checks that
all required names exist, builds the full Lean library, audits their axioms,
and executes `tests/PrecisionSmoke.lean`. A successful report includes the
level inventory and all relevant source hashes. A successful audit of listed
theorems does **not** by itself prove a new claimed property; the scope and
premises of each actual theorem must be reviewed. No native L4 is claimed.

The first L3 claim is narrow: exact rational outward rounding onto a binary
fixed-point grid, and integer log-MH decision using correctly ordered
certified bounds. The endpoint rounding error is strictly smaller than one
grid unit. `Word64.lean` implements the signed 64-bit path with word-only
overflow detection (including the extreme negative integer). No wrapping
subtraction is returned as an enclosure; `Escalation.lean` proves exact
arbitrary-integer fallback and same-address escalation. This is **not** an
IEEE binary32/64/128 arithmetic theorem. The budget counts grid fractional
bits, not the floating-point format's significand bits. Input intervals
must enclose one fixed mathematical proposal and random variate. Returning
`ambiguous` or exhausted cannot be reinterpreted as rejection. Both the
proposal's numerical validity and the variate/enclosure generation still
require proof. The actual Rust implementation, including compiler/IR
correspondence and all called operations, is a separate L4 obligation.

Exact HMC now discharges Gaussian momentum normalization for positive
diagonal mass. It proves equality to a product of Gaussian measures and
exact position reversibility and invariance given target normalization.
Symplecticity is proved for the Frechet derivative of the actual leapfrog
map and the repeated trajectory under symmetric kick/drift Jacobians.
The local-to-global numerical error bound uses certified Lipschitz and local
defect constants; it does not guarantee that approximate shears preserve
volume or that an approximate continuous transition is stationary.
Dense mass, AD and RNG refinement, adaptation and convergence remain open.
SoftAbs is even and its matrix congruence and inverse are SPD for an
invertible eigenbasis; differentiability and the implicit RMHMC solver
remain open. The integer categorical selector's uniform-rank preimages
have exact cardinality, but producing unbiased finite random ranks and
quantizing continuous weights are separate tasks.

## Round 5: numerical foundations across inference families (Lean only)

The scope ledger now distinguishes executable, certified numerical components
from whole algorithms. Exact rational/integer implementations can satisfy L3
for their stated finite representation even though a future hardware float or
native implementation needs a separate proof. A successful interval result is
an enclosure of the specified exact real value; it is not evidence that a
rounded midpoint has the same invariant distribution. A failure (`none`) is
not a valid MCMC rejection, successful optimization convergence or an arbitrary
resampling substitute. Any retry must obey the original algorithm's randomness
and state contract. Finite-word rejection requests a new uniform source word;
precision refinement of a fixed proposal instead keeps its original draw.

New scope certificates:

| Scope | Checked property | Remaining boundary |
|---|---|---|
| Finite integer MH | Executable conditional rank transition, exact event counts, kernel equality and detailed balance | Ideal uniform rank inputs, not an actual PRNG; nonzero target total for a probability |
| Rational intervals | Signed products, positive reciprocals, dyadic rounding, vector/matrix sums | Input enclosure generation, performance and hardware correspondence |
| Exponential | Taylor truncation error and range reduction | Budget selection, efficient evaluation and other elementary functions |
| Binary rounding | Nearest-even local lattice rounding, finite FP32/64/128 parameter envelope | Correct binade selection, renormalization, overflow semantics, special values and hardware |
| HMC | Complete fixed-length phase-space interval transition and cache equivalence | Box oracles, exact Gaussian and log-uniform generation, dense mass, adaptation, actual rounded-state law |
| NUTS | Local certified U-turn stop/continue, integer subtree rank merge | Complete dynamic tree, stopping/selection invariance, continuous mass draws |
| SoftAbs | Stable scalar enclosure, sign symmetry and exact zero value | Spectral derivatives, eigensolver and full matrix metric |
| Implicit solver | Scalar residual/uniqueness bounds and root enclosure | Existence, vector contract, reversibility and volume preservation |
| Optimization | Bounded Armijo search, L-BFGS recursion and positive inverse-Hessian quadratic form | Full optimizers, history policy, convergence, Newton-CG |
| VI | Mean-field and full-rank affine transform and finite average enclosures | Gaussian law, ELBO gradient/entropy, stochastic optimizer |
| SMC | Exact finite-source integer resampling counts; normalized weight intervals | Full annealed/particle filter process and continuous weight draws |
| SMC expectation | Finite-history one-step Feynman-Kac and evidence identities (L1) | Discharge conditional means, multi-step proof and continuous/adaptive laws |
| Execution | Checked word/rank codec, finite-array gather, masking and permuted interval reductions | Full RNG addressing, actual PRNG, parallel memory and hardware semantics |
| AD tape | Executable exact input/key lookup (L2) | Payload correctness and actual AxiomAD integration |

`roundLocal` requires an explicitly selected exponent. Its error bound is
half that quantum, including tie handling, but it does not select the correct
IEEE exponent or renormalize an overflowing mantissa. `midpointIf` certifies
absolute error against an independently enclosed exact value. Therefore none
of the listed formats is declared sufficient for an entire algorithm or model.
The rational reference can be slow (especially Taylor sums and range-reduction
powers); no performance or ESS claims are made. `boxTransition` is a conditional
L3 enclosure algorithm, not an executable point-valued continuous HMC chain.

The high-level family records stay at their earlier mathematical/specification
levels until complete family-level obligations are discharged. The exact
finite integer MH route is the first scoped complete transition with a counted
finite-randomness law under its input assumptions. No Rust code or native L4 is
introduced. See `verification/levels.json` for the reviewed scope/limits and
`verification/obligations.json` for all outstanding dependencies.

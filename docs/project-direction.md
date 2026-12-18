# AxiomInfer: product direction and definition of done

This document sets the intended end product and engineering order. It does not
promote the verification status of anything in the repository. The detailed
[algorithm contracts](algorithms.md), [API design](api.md),
[execution/precision policy](execution.md) and [verification policy](verification.md)
remain normative for their respective domains.

## 1. Why the project exists

AxiomInfer shall be a modular statistical inference library in which the
mathematical algorithm, executable reference, numerical implementation and
native backend can be related by checked proofs. The user supplies a model
and data; the library supplies inference, diagnostics and a reproducible account
of how the results were obtained. It should eventually be practical for
high-dimensional and ill-conditioned scientific models, not only small examples.

The project has two simultaneous goals:

- **Correctness:** explicit algorithm semantics and assumptions, independently
  tested executable references, sound numerical guarantees and native refinement.
- **Performance:** efficient model evaluations and reusable AD tapes, efficient
  memory and kernels, CPU-parallel and GPU execution where justified. Select
  a plan based on evidence, not an assumption that more precision or GPU is
  always faster.

A fast, uncertified implementation is a candidate, not a certified release.
A proved mathematical lemma with no usable inference path is a prerequisite,
not a completed product.

## 2. Intended product and boundaries

| Area | Initial full algorithm target | Later extension |
|---|---|---|
| MCMC | Euclidean HMC (diagonal, then dense SPD mass), dynamic multinomial NUTS, SoftAbs RMHMC; finite MH as a foundational reference | Other transition kernels and separately justified adaptation |
| Optimization | Gradient descent/Armijo, L-BFGS, trust-region Newton-CG | Constraints, stochastic and specialized methods |
| Variational inference | Mean-field and full-rank Gaussian ADVI | Low-rank families, flows and other estimators |
| SMC | Annealed SMC and bootstrap particle filtering with multinomial resampling | Adaptive tempering and separately proved alternative resampling or particle MCMC |
| Execution | Serial CPU reference, then efficient Rust serial CPU | Multichain/particle CPU parallel, GPU and hybrid; only for eligible plans |
| Interface | Typed Rust API with streaming and checkpointing; later Python/NumPy/xarray | Further language bindings if demand justifies them |

AxiomAD owns differentiation and its related compiler/runtime evidence.
AxiomInfer owns inference algorithms, their use of derivatives, transition and
estimator laws, and end-to-end integration. Reuse shared numeric verification
from AxiomAD and FloatSpec when the actual revisions and contracts match.
Do not start a parallel AD compiler or claim inherited correctness from
candidate source paths. AxiomGP can provide model and stochastic-process
problems through the same provider interface; an application such as AxiomGeo
can use that interface without putting geophysics in the inference core.
These integrations are design targets, not dependencies silently added today.

Do not attempt to support all probability languages, model families, precision
formats or devices before one complete path is reviewed. Keep exact finite and
rational references useful even if a faster native implementation is added.

## 3. User-visible contracts

A request includes model/data identity, parameter order, transformations and
support, algorithm and configuration, precision/backend plan, seed or source
contract, and lifecycle options. Interpret a model's log density relative to
the stated base measure. Define how invalid, zero-density and boundary inputs
are represented; the Jacobian for a constrained-to-unconstrained transform is
part of the model contract. MAP in transformed coordinates is not automatically
MAP in original coordinates.

For dimension D and batch B, the provider has these explicit shapes:

| Capability | Input | Result |
|---|---|---|
| log density | position (D,) | scalar |
| fused log density + gradient | (D,) | scalar and (D,) |
| HVP | position (D,), direction (D,) | (D,) |
| full Hessian | (D,) | (D,D) |
| metric directional derivative | (D,), direction (D,) | matrix/operator action with declared dimensions |
| batched value + gradient | (B,D) | (B,), (B,D) |

Treat zero-dimensional models as valid where the algorithm permits them.
Declare dtype, layout, domain, orientation and coordinate order, including for
derivatives of the Hessian required by SoftAbs. Capability mismatches must fail
explicitly. An AD tape belongs to its actual input, model/data revisions,
generation, derivative order, precision and execution owner. No hash or
pointer alone establishes semantic equality.

The result API is family-specific; these are semantic shapes, not a committed
Rust struct ABI. Keep axes named and record any variable-length iteration or
stage history explicitly.

| Result family | Essential data |
|---|---|
| MCMC | positions (chain, draw, parameter), per-draw sampler statistics, separate warmup and frozen configuration, chain termination/status |
| Optimization | final position (D,), objective, gradient/stationarity and terminal reason; per-iteration history |
| VI | variational parameters (D,) and scale or factor (D,D), objective/ELBO and diagnostics, optional approximate draws (draw, parameter) |
| SMC | particles (particle, parameter), weights (particle,), stage diagnostics, ancestry and evidence estimate when defined |

All results identify model/algorithm revisions, actual backend/precision,
random-address scheme, timings, diagnostics, supported certificate scope,
and unresolved/unsupported conditions. Make checkpoint/restore and split-run
continuation explicit; a checkpoint ties to configuration, model/data, tape
and logical random progress, not just the current position. Never report
unsuccessful work as a valid draw or successful fit.

## 4. Correctness chain

For each supported algorithm, precise variant and backend:

1. **L0 — specification:** freeze the mathematical target and transition or
   estimator, domains, hypotheses, error taxonomy, stopping/budget rules,
   random-source law and measurable outputs.
2. **L1 — mathematics:** prove that actual specification's relevant correctness
   law. MCMC needs kernel/target invariance (mixing only under stated
   assumptions); optimization needs descent/stationarity or another precise
   guarantee; VI needs the objective and gradient/estimation contract; SMC
   needs the appropriate conditional laws, evidence and convergence.
3. **L2 — executable Lean:** implement the complete scoped path with fallible
   inputs, finite budgets, validated shapes and deterministic tape replay.
   Prove refinement including non-success outcomes; compare to independent
   rational or analytic oracles.
4. **L3 — numerical:** prove enclosure/rounding and error contracts for the
   operations, propagation through the actual algorithm, and sound certified
   decisions. State quantization, supported domains, failure/cap policy and
   estimator/transition validity. A certificate of an exact decision is not
   the same as a certificate of a rounded state or a complete run.
5. **L4 — native:** prove correspondence of the concrete Rust/backend path to
   the stated reference and numeric model, including transitive calls,
   source/IR binding, AD, RNG, memory, ABI and execution behavior within a
   reviewed trust model. Bind evidence to exact build identity. The six-gate
   closure policy in the existing worklist applies to every registered scope.

Stages are obligations, not a single global percentage. Prove an exact integer
primitive at its own scope; do not promote the use of that primitive in a
complete HMC transition without all additional contracts. Keep proof assumptions
separate from facts that the implementation actually discharges.

In particular, an ideal independent stream and a deterministic seeded PRNG
have different probability statements. Prove addressing, packing, replay,
finite-source transformation laws and supported statistical assumptions
separately. Never claim independent draws from a key alone. Fixed-proposal
precision escalation must preserve its draw and reference state. A retry in
word rejection consumes an explicitly new addressed word. An unresolved
energy, implicit root, support check or numerical cap may not silently become
valid rejection or arbitrary ancestor selection.

## 5. Milestones and acceptance

| Milestone | What must exist before calling it complete |
|---|---|
| M1 Shared substrate | Finish checked MIR/IR semantics and input boundaries for the ten current primitives; validate the trust boundary; audited model-bound AD/FloatSpec adapters, addressed randomness and numeric contracts for chosen initial operations |
| M2 Complete Lean paths | Actual scoped MH, HMC, dynamic NUTS, RMHMC, optimization, VI, SMC paths with reference and numeric proof/acceptance obligations discharged for their declared domains; independent tests including failure and adversarial inputs |
| M3 First native end-to-end | CPU-serial HMC with a declared model/derivative/source domain, real start-to-finish execution, lifecycle, diagnostics, verified operation/transition correspondence and reviewed L4 gates for that exact scope; finite MH reference and controls retained |
| M4 Broaden native inference | Apply the same discipline to NUTS and SoftAbs RMHMC, then optimization, VI and SMC. Dense metrics, spectral crossings and root solving are separate from diagonal HMC. Each algorithm can progress independently once its dependencies exist. |
| M5 Usable library | Review low-level Rust API and high-level builders, checkpoint and streaming results, versioned schema and Python bridge with contract tests; expose only actually supported plan/certificate status |
| M6 Scale and compare | Independent CPU-parallel/GPU/hybrid refinement, frozen benchmark protocol, accuracy/calibration and resource measurements, release records for each supported feature |

M1/M2 work can run in parallel and be delivered in small proof rounds. M3 is
the proposed first release-sized slice, not permission to promote HMC today.
Keep the broad registered family gates open until their original requirements
are met. If production features expand their scope, add separately reviewed
obligations rather than reducing existing gates. Begin benchmark protocol
and analytic fixtures early, but performance claims require actual runs.

Release readiness for a supported path means:
- the advertised algorithm, input domain, outputs and failure semantics work
  end-to-end; the exact public feature combination has reviewed evidence;
- full uncertainty/accuracy claims are justified, and calibration and
  adversarial/failure tests replay; no success is inferred from silence;
- a fresh full audit, not just incremental receipts, passes with pinned
  revisions and reviewed axiom/trust policy; a native certificate is issued by
  a real verifier, not by inserting a level manually;
- installation, examples, result schemas, limitations, and reproducibility
  information are available; unsupported configurations fail clearly;
- performance is measured fairly against a pinned relevant baseline and
  reported together with accuracy, numerical error and resource use.

The [benchmark protocol](../benchmarks/plan.md) covers analytic normal and
Beta–Bernoulli models, GLMs, GP regression and adversarial targets. Preserve
independent reference inputs/expectations. Measure relevant quantities (ESS/s,
MCSE, divergences, accuracy, optimization/VI/SMC diagnostics, latency, memory).
A speed comparison between distinct algorithms cannot prove identical
semantics. No universal mixing or fastest-sampler claim is intended.

## 6. Handoff from the current baseline

Round 99 has 63 registered scopes (59 L3, four broad L0), 378 open gates,
32 major obligations, 26 deferred acceptance cases, and zero registered L4
scopes. Ten serial native integer primitives have exact matched release MIR
text; six have checked fixed-subset decoders. This is not a complete native
backend or independently verified extraction. The new
[work packets](../research/agent-work/packets.json) provide routing and
dependency order, with the remaining four decoder paths as immediate targets.
Always re-read the live registry and newer source notes before starting work.

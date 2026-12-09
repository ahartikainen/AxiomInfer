# Execution, autodiff tapes and floating-point verification

## Execution semantics

The backend selector must choose among **certified** algorithms and plans;
performance cannot waive correctness. Begin with one exact serial semantics.
CPU serial, CPU parallel, GPU parallel and hybrid must refine that semantics
with an explicit randomness contract and numeric model. Distinct kernels or
reduction orders can require distinct numerical refinement theorems; equal ideal
real expressions are not necessarily equal floating-point programs.

`scheduledRound` proves a permutation of independent chain work slots gives
identical chain-indexed results for pure steps and the same logical random inputs.
`independent_product_invariant` covers the finite product-law case. Neither is
a proof of actual GPU hardware, races, RNG independence or asynchronous mutation.
Future CPU/GPU refinement must establish buffer ownership, no races, barriers,
exactly-once work, memory safety, correct reduction trees, device transfer and
exception/cancellation behavior. Cross-chain mass adaptation and SMC resampling
need synchronized stages; their joint state is not independent chains. A single
Markov chain is serial in transition time unless a particular parallel algorithm
has been proved. GPU parallelism is useful across chains, particles, proposals
or within one log density/linear algebra evaluation. NUTS needs explicit
active masks/compaction; no padding may consume another chain's random address.

## AxiomAD tape contract

Typed model calls: value; gradient; fused value+gradient; HVP; full Hessian;
metric and metric directional derivatives. All dimensions and coordinate order
are explicit. AxiomAD is a provider, not a dependency that proofs assume is
already fully certified. The model contract is a real derivative theorem;
FloatSpec/AxiomAD supply per-operation numerical and native evidence later.

Use a graph/immutable operator program shared when justified; each evaluation
owns its mutable primals, adjoints, workspace and RNG addresses. Tape key includes
run/chain, input/model revisions, evaluation/generation, device/backend, derivative
order and precision. The actual input is also compared by the Lean reference
contract. No pointer alias or hash alone proves semantic equality. Reuse an
immutable cached logp/gradient only at exactly the certified model/input, and
invalidate on precision/parameter/model/device change. Reset adjoints or use
new buffer per reverse sweep; certify checkpoint/recompute equivalence. GPU
batched tape uses explicit axes (batch, parameter) and masks, no shared mutable
adjoints across chains. HVP may use forward-over-reverse; RMHMC needs nested AD
and metric derivatives; prove selected differentiation strategy and derivative
coverage. Keep model parameters/data and dynamic branches tied to actual trace.

Randomness: logical addresses (run, chain/particle, transition/stage, purpose,
draw) are schedule independent. Counter-based PRNG mapping, finite counter
packing, no wrap/collision within declared bounds, variate transforms and ideal
randomness/distribution error are future obligations. Hardware randomness and
bitwise replay are distinct from statistical independence. Reuse exactly the
same logical random draw on precision escalation. Checkpoint contains stream
position, state, warmup status and model/config/backend identity.

## Precision policy

Use IEEE binary32 (24 significant bits), binary64 (53), binary128 (113).
Do not confuse binary128 with x87 extended, double-double or arbitrary precision.
Availability of binary128 hardware, Rust operations and GPU support is an open
backend question. A software/reference high-precision implementation may be
needed. No precision is declared sufficient merely from the sampler's name.

| Algorithm | Initial engineering candidate (NOT certified) | Sensitive operations |
|---|---|---|
| MH/HMC | FP64 reference; FP32 candidate for certified portions | logp/energy differences, integration, RNG, acceptance |
| NUTS | FP64 reference; mixed batched FP32/64 candidate | log-sum-exp, dot products/U-turns, tree weights and stopping |
| SoftAbs RMHMC | FP64 baseline, FP128/MP reference or fallback | eigenvalues/gaps, repeated eigenvalues, logdet, solves, cancellation, implicit integrator |
| L-BFGS/Newton-CG | FP64 reference, mixed matvecs candidate | curvature, line search, residual, negative curvature |
| Gaussian ADVI | FP32/64 candidates | exp/softplus, entropy, gradient variance, reduction |
| SMC | FP64 weights/reductions candidate; FP32 model candidate | log weight degeneracy, ESS, CDF/resampling boundary |

For every operation establish finite-domain/range assumptions, roundoff,
underflow/overflow, special values, elementary function error, accumulation and
FMA/reassociation behavior. Bound error over the actual trajectory and compare
quality with a higher-precision reference. Certify per-model/per-region and per
backend plan; include model conditioning, tolerance, arithmetic implementation,
precision flags, RNG, and derivative error. Never promise universal FP32 or FP64
sufficiency. Test subnormal/flush-to-zero behavior. Use FloatSpec when its pinned
API can be imported and AxiomAD numerical evidence for supported operations.

An enclosure comparison is sound if true values lie within the intervals:
accept iff upper(log u) <= lower(log threshold); reject iff lower(log u) >
upper(log threshold); otherwise ambiguous. Tighten bounds or increase precision
with the same draw. A finite precision cap needs a justified failure rule; a
state-dependent automatic reject or discard can bias MCMC. A certificate for
the comparison alone does not certify the proposal distribution or invariant
measure. A discrete float-state chain cannot equal a continuous target in total
variation; use a discretized reference or metric/observable-specific bounds.

## Automatic planning

Capability check -> proof/precision eligibility -> resource feasibility ->
reproducible pilot benchmark -> choose a plan and freeze it for production unless
adaptation is separately justified. For exact refinement, a schedule-only change
can be semantically transparent; otherwise it is a new transition. Objective:
ESS/s and MCSE/tolerance for MCMC, accuracy vs time for VI/optimization, estimator
variance/accuracy vs time for SMC. CPU/GPU crossover is model/device dependent.
Keep both measured and proved cost records (including transfers and warmup).

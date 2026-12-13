# Round 83 — exact finite bootstrap filter and replay

This round supplies an executable, independently audited **two-state finite
reference**, tied to the existing `two_state_hmm` frozen model. The new
namespace is additive, outside the existing certified source context. It does
not change any proof receipt, existing fixture, declared level or readiness
gate. It is not a continuous SMC or native implementation.

## Reference contract

`AxiomInferFiniteReference.Bootstrap` implements the following:

* A rational finite law (`Law`, `expect`, `bind`, `push`) and exact independent
  products. A two-state observation potential is nonnegative; mutation entries
  are probabilities in [0,1]. These are arbitrary nonnegative potentials, not
  necessarily normalized observation distributions.
* `laneEvents` enumerates **every** ancestor index and both mutation results,
  retaining zero-mass outcomes. `normalizedEvents` is used when total weight
  is positive. No finite random-number implementation is assumed independent.
* `step` uses the actual labelled tape, verifies the stage, nonempty population,
  positive incoming evidence, logical stage cursor, exact lane count and
  positive probability of each specified event. It weights, resamples and
  optionally propagates. A terminal stage has no mutation. Zero weight causes
  explicit extinction with an empty lane tape; invalid or impossible tapes
  return `none`. `run` has absorbing extinction, so no further tape entries
  are consumed after extinction. Failure does not return a partial state.
* `stageLaw` analytically sums out ancestor labels and enumerates ordered child
  populations. The generic product-marginal proof covers every test function
  of this population. `labelled_step_refines` proves each positive-mass
  labelled product outcome is admitted by `step` with the same population,
  evidence and cursor. `hmmLaw` validates the prior, all stages and nonzero
  particle count before returning the finite law. The lower-level law helpers
  are algebraic reference definitions; use `hmmLaw` for checked inputs.
* Exact universal expectation results include normalization and nonnegative
  mass, the unnormalized Feynman–Kac test-function identity, evidence
  unbiasedness, and unnormalized state-mass unbiasedness. The independent
  offspring sum and average have exact second moment/variance identities.
  A random normalized particle fraction is **not** claimed unbiased for the
  normalized posterior. Full-filter finite variance is enumerated and checked
  independently, rather than claimed as a universal closed-form bound.
* Split/replay is an in-memory typed-tape property; this round does not supply
  JSON, cryptographic source identity, a generator, continuous-source
  refinement or actual native checkpoint persistence.

Enumeration is exponential in particle count and stage count. It is a small
regression oracle, not the intended high-performance sampler. No IEEE or
native L4 correspondence follows from exact rational arithmetic.

## Independent acceptance checks

The fixture generator uses the existing frozen HMM observation likelihoods,
prior and transition probabilities. It computes a forward unnormalized HMM
measure and separately uses binomial count-state dynamic programming over
particle counts, evidence and extinction, not the Lean ordered enumeration.
The 703 guards include full and prefix laws for n=1,2,3 (plus empty and
extinction/deterministic cases), all labelled event tables, full labelled
product pushforwards, deterministic tape execution and rejection, split/replay,
and checks of evidence/unnormalized state means, second moments, covariance
inputs and variances. It distinguishes extinction from invalid input and
nonlinear random posterior fractions from unnormalized quantities.

The 73 named theorems are compiled with warnings as errors, and a separate
axiom inventory rejects missing, duplicate and nonstandard axiom records.

```sh
python -m tools.finite_reference_cases check
python -m unittest discover -s tests -p test_finite_reference.py -v
python -m tools.audit_finite_reference --out build/round83-bootstrap-audit
```

Use `--direct` for the verified offline Lean/Mathlib cache, with the restored
environment's `PATH`, `LEAN_PATH` and `MATHLIB_ROOT`. The offline audit checks
the pinned Lean revision, Mathlib and eight package revisions and rebuilds the
extension. It reuses installed dependency oleans, not a fresh Mathlib build.

For the previously outstanding Round 81 groups, the new selected-group offline
replay command builds the actual source-hash-checked import closure and records
each module and guard result independently. Core warnings are recorded (matching
the original audit's Lake build); fixture warnings are errors. An interrupted or
failed group remains unverified. Run only against the pinned restored toolchain:

```sh
python -m tools.replay_pre_rust_groups --group VIRun --group Adaptive --group Spectral --out build/round83-pre-rust-replay
```

The original full audit and all workflows remain unchanged. The new finite law
substantially exercises `complete-smc-finite-hmm-law` and the frozen finite HMM
model-validation requirement. That deferred acceptance vector remains in the
original registry: review integration with the existing SMC reference and the
broader source-law contract before closing it. The continuous model, adaptive
pilot/production, RMHMC spectral/convergence, full NUTS, general optimization,
VI and integrated warmup/checkpoint acceptance gates remain open. No Rust or
GitHub Actions run is required for this extension.

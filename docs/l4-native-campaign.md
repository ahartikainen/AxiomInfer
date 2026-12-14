# Full L4 worklist: Round 93

The Round 91 hosted run passed all 91 previously pending registered guards, all
2,305 additional guards, and 324 theorem axiom inventories. This establishes the
frozen test baseline, not universal reference or native correctness.

## Exact remaining inventory

- 63 scopes (59 L3, 4 broad L0), six gates per scope: **378 open gates**.
- 32 major mathematical/implementation obligations, with dependencies.
- 26 deferred acceptance specifications: 3 frozen-vector review candidates,
  19 partial-evidence cases, 4 missing linked executable evidence.
- 126 reference/numerical and 252 native gates. None is automatically closed.

`verification/round93/l4-worklist.json` enumerates every gate, prerequisite,
reviewed reference source, major obligation and native candidate link. It is a
planning artifact, not a certificate. Regenerate/check via
`python -m tools.l4_native_plan generate` / `check`. A gate is not a single proof;
the number of additional theorem declarations cannot be known until concrete
implementations, supported formats, algorithm policies and trust boundaries are
fixed. Adding proof names to the worklist is not a gate closure.

## Shared dependency order (can overlap in development)

| Stage | Obligations | Required deliverable |
| --- | --- | --- |
| 1 | F01, E01, S01, L401 | Exact integer primitives, checked extraction, address and uniform-word laws; actual RNG separate |
| 2 | AD01, AD02, F01, F02 | Pin the audited AxiomAD revision and FloatSpec, bind data/model/derivatives, actual floating-point error/failure contracts |
| 3 | P01, P02, H01–H04, N01–N02 | Normalized transition laws, Hamiltonian integration and complete dynamic stopping/selection, numerical refinement and adaptation |
| 4 | R01–R04 | General dense SoftAbs calculus, model-bound solver and spectral/root convergence, exact RMHMC policy and native transition refinement |
| 5 | O01–O03, V01–V02, S01–S03 | Complete optimization, stochastic VI and finite/continuous SMC contracts under explicit assumptions; actual executable references |
| 6 | L201, L401, E02, E04, B01 | CPU-serial full native paths, checked source/IR, all-input semantic refinement, lifecycle, replay, independent tests and certificate review |
| 7 | E02, E03, B02 | Independently verify supported parallel/GPU/hybrid paths and only then compare performance and calibration |

A proof or passing fixture may support multiple scopes. The existing L0 family
scopes cannot be promoted just by narrowing them. Do not equate ideal independent
uniform words with the output of a deterministic PRNG, or proof of arithmetic
with correctness of the complete transition. Every certification decision must
be checked against the existing six-gate policy.

## Round 93 native slice

`native/` is a private, dependency-free CPU-serial Rust crate, not the full
inference library. It contains checked signed arithmetic, fixed-grid log-MH
comparison, exact categorical rank selection and bounded word rejection mapping,
mixed-radix pair codec, four-word logical address encoding and exact
integer-weight single-ancestor selection. Overflow, zero total, ambiguity,
invalid input and retry have distinct results. All endpoints must already be on
the same grid; no claim is made about generating these enclosures. There is no
floating-point implementation, full sampler, AxiomAD FFI, actual PRNG or parallel
backend. Do not use the candidate as a certified inference backend.

Lean models in `AxiomInferNativeReference/Foundation.lean` establish all-input
properties of the modeled operations, including the exact rank count and
conditional ancestor preimage count. The native vectors are independently
generated from Python big integers and compared against both Lean and Rust.
The Rust audit matches the full release MIR bodies of add/sub/mul against a
reviewed exact template at the pinned compiler revision. Lean proves the
corresponding wrapped arithmetic and overflow-check semantics. This is a
restricted template/semantic bridge, not independently verified extraction or
a proof of the Rust compiler, std implementation, MIR interpreter or machine
code. The other seven bodies are inventoried only. The actual Rust refinement
and build-attestation gates remain open.

Run the existing **AxiomInfer development audit**. It replays the native-reference
Lean suite and includes Rust debug/release conformance, clippy, format checks,
compiler identity, MIR and source-bound candidate evidence in the single
`zip-AxiomInfer-development-evidence-...` artifact. The older evidence remains
subject to the same-source checks; no historical receipt is silently promoted.

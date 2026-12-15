# Round 96: exact release MIR binding and typed word semantics

## Scope

Round 93 produced ten CPU-serial primitives and matched the complete MIR
bodies of signed add/subtract/multiply. Round 95 proved several handwritten
loop and branch models. Round 96 binds **all ten** complete public MIR bodies,
including every basic block, and the rest of the emitted module text to the
pinned release build. The pinned Rust version is 1.100.1, commit
`20ddd01716a87c0fcf06ae4752d85a4abc15bcdf`, target
`x86_64-unknown-linux-gnu`, with the existing Cargo lock and release overflow
checks. A fresh audit uses the actual `--emit=mir` output; any byte difference
fails closed. The reviewed file is the same byte sequence emitted in hosted
Round 93 (run 49212396061).

The `AxiomInferRound96.WordMir` module uses actual fixed-width Lean `UInt64`
operations and `BitVec 128` add/multiply/divide/remainder. It proves all-input
refinement of the reviewed arithmetic/control-flow abstraction, not a proof
that an arbitrary MIR parser or the Rust compiler implements that abstraction.
The outer `Option` in trap-aware models distinguishes a machine assertion
failure from an ordinary invalid/overflow/retry result. The public Rust API
is unchanged.

| Native function | Semantic model | Reviewed control-flow obligation |
|---|---|---|
| `add64`, `sub64`, `mul64` | `mirChecked` | Signed overflow flag selects `None` or the exact wrapped result; reuse the earlier signed-word proof. |
| `mh64` | `mirMh` | Reversed interval validation, both signed overflow flags, zero clamp, accept/reject/ambiguous ordering. |
| `pack_pair` | `mirPack` | Low/radix guard, checked multiplication, checked addition; the `AddUnchecked` block is dominated by the nonoverflow branch. |
| `bounded_rank` | `mirRank` | Zero/capacity guard dominates division, cutoff product fits u128, retry threshold, and the remainder fits u64. |
| `select_rank` | `mirScanFrom` | Abstract immutable slice iteration and count increment; no subtraction underflow; no count overflow under the admitted length bound. |
| `encode_address` | `mirEncode` | Widen u32 fields; multiply/add assertions cannot trap; the common pack guard is unreachable. |
| `decode_address` | `mirDecode` | Fixed four-word field order, unsigned division and remainder; the earlier cast bounds prove no loss. Both codec round trips hold. |
| `resample_one` | `mirResample` | Every intermediate sum fits u128, early total-capacity check, bounded rank and selection; no modeled assertion failure or spurious inconsistency on admitted slices. |

## Evidence and gate status

- 29 theorem declarations (including three restated signed-word results).
- 688 guards: the original 577 independently generated native vectors replayed
  against the new models, plus 111 explicit machine-boundary cases.
- `native_mir_bridge` reconstructs the exact source-bound Lean suite plan and
  binds each body to its named model/theorems; it first verifies the existing
  native receipt. The collector requires both receipts before declaring the
  regression job complete. The separate Lean suite must also pass.
- Existing registries, 63 scope IDs, all 378 gate IDs, 32 major obligations
  and 26 deferred acceptance specifications stay unchanged. These additional
  subtask results are **not** promotion of any broad L4 gate.

## Remaining dependency and extraction boundary

The full-text matcher and the manual translation into these Lean models are
trusted. Matching all ten functions does not verify Rust's compiler, `core`
operations, MIR interpretation, trait methods, memory or pointer provenance,
array/slice layout, the implementation of `Enumerate::next`, or machine-code
semantics. The iterator model assumes a valid immutable slice of length
less than 2^64 and the abstract list/count iterator law. The enum and tuple
layout used by the abstraction is likewise a semantic assumption. The review
requires a checked extractor or verified translation validation for the exact
subset, and closure of these primitive/standard-library obligations, before
native-refinement and dependency gates can close. The exact MIR text also
contains derived functions and allocation constants, so its matching does
not imply their semantics have been proved.

No FloatSpec or AxiomAD dependency is silently added: IEEE arithmetic,
model-provider/FFI correspondence, PRNG laws and complete inference backends
are still open. Next priorities: (1) verified translation/primitive semantics
for the actual extracted MIR, including slice iteration; (2) bind an audited
FloatSpec/AxiomAD revision and prove binary floating-point operations and
provider contracts; (3) implement complete CPU-serial reference-bound
inference and close its individual gates; (4) independent parallel/GPU
verification and source/build attestations. An independently checked build
or release audit must not treat a cached development receipt as fresh.

## Hosted replay

Run `gh workflow run development-audit.yml -f mode=incremental`. Round 96 is a
new suite. The existing suites may be reused after their normal source and
provenance checks; the regression and provider jobs are still fresh. Full
mode remains available for independent replay. Only the consolidated `zip-`
artifact is needed.

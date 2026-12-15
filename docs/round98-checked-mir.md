# Round 98: checked signed MIR decoder and interpreter

Round 96 binds the complete pinned release MIR bytes to reviewed manual models.
Round 98 adds a second, narrower route for `add64`, `sub64`, and `mul64`:

1. Regenerate the exact three function bodies and normalized line lists from
   `verification/round96/reviewed-native.mir`. The native regression still
   requires the actual compiler-emitted full module to match those bytes.
2. Decode declarations, instructions and terminators in Lean into a typed
   five-block program. Unknown lines, wrong types, opcodes, projections,
   control-flow targets, storage operations and trailing instructions fail
   closed. Layout whitespace may vary in this decoder, but the native audit
   continues to require exact module bytes.
3. Accept the decoded graph only if it equals the proved graph for the requested
   operation. The interpreter actually runs that graph, tracks live versus
   initialized versus dead local slots, follows overflow-dependent branches,
   and distinguishes an invalid execution from an ordinary `Option::None`.
4. Prove that any accepted graph executes to the exact signed 64-bit result or
   returns overflow, never an interpreter failure. Concrete normalized bodies
   are checked by `decide` in the kernel; no `native_decide` axiom is used.
   Raw string normalization and parsing of the actual body are additionally
   replayed by executable guards. The concrete raw-text refinement theorems
   state the normalization equality as an explicit premise.

## Evidence

- 20 theorem declarations; all-input signed arithmetic, checked graph execution,
  overflow equivalence, exact success and fail-closed behavior.
- 300 independent guard cases, including all 243 existing signed Rust vectors,
  42 mutated MIR bodies, 9 accepted body/normalization/layout cases and 6
  malformed interpreter-state/termination tests.
- The new independent suite `round98-checked-mir` uses only Lean core imports;
  earlier proof suites and their source dependencies are not modified.
- The generated atlas includes the new pending suite, proofs, and cases.

## Remaining trust boundary

This is a checked decoder of a fixed textual subset, not a general MIR parser,
verified extraction pipeline, or native machine-code proof. Local and block
numbering, declaration grammar and the recognized operation set are fixed.
The Rust compiler, the fidelity of `--emit=mir` output, the host file matching
and generator, the Rust meaning of the modeled operations, `cold_path` being
non-observable, and ABI/code generation remain trusted. The proof of accepted
execution is over the Lean operational semantics; it does not prove that the
Rust compiler emits or runs that semantics. The other seven native primitives
still use Round 96's reviewed abstractions. Slice memory/provenance, iterator
and library-body semantics remain open. No floating-point, RNG, AxiomAD, FFI,
GPU or complete sampler certification is claimed. None of the 378 gates or 63
levels is promoted.

Run `gh workflow run development-audit.yml -f mode=incremental` after applying.
The 13 previous Lean suites should qualify for reuse; the new suite, provider
and native/Python regression still execute. After a successful audit use
`python scripts/update_verification_progress.py --record-run RUN_ID` to record
its matching evidence in the atlas.

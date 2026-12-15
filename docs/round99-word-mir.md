# Round 99: checked unsigned word MIR and address codec

The next local proof batch extends Round 98's checked signed arithmetic subset
with three independently decoded optimized MIR bodies: `bounded_rank`,
`encode_address` and `decode_address`. The pinned full release MIR digest is
unchanged. No Rust code or existing mathematical suite is modified.

## Evidence and contracts

The independent `round99-word-mir` suite includes 80 theorem declarations
and 264 executable guards. It uses only pinned Lean core imports.

- A typed-value register interpreter rejects uninitialized reads, wrong value
  tags, invalid field indices, zero divisors, overflowing unchecked arithmetic,
  failed assertions and exhausted fuel. It records exact storage markers in the
  parsed graph. Block-level proofs compose using checked intermediate states.
- `bounded_rank`: for every admitted unsigned word, the parsed graph implements
  the exact invalid-bound / retry / remainder contract. The 128-bit quotient and
  cutoff multiplication fit; accepted remainders fit both the bound and u64.
- `encode_address`: for every valid chain and purpose u32, the actual graph's
  checked multiplication and addition do not overflow, and the result preserves
  the field order `[run, chain*2^32+purpose, transition, draw]`.
- `decode_address`: for every admitted packed u64, the quotient and remainder
  fit u32; both casts preserve their values. Field extraction and output order
  are verified. The pack/unpack identities, injectivity on admitted digits,
  and both graph executions on the opposite result's fields are proved.
- All three exact normalized function bodies decode to the proved graph by
  kernel `decide`. The concrete raw-text refinement theorems retain an explicit
  normalization-equality premise, exercised by executable tests.
- All 75 original independent native vectors for these functions are preserved.
  The 173 corrupted-text cases challenge every non-closing normalized line at
  its actual location plus targeted opcode, branch, constant, projection, cast,
  result-order, truncation and trailing-text mutations. The other guards check
  normalization, accepted layout variants and malformed execution states.

## Trust boundary and remaining work

This is a fixed textual subset with a reviewed line-to-instruction mapping and
frozen module hash, not independently verified extraction or a general Rust
MIR parser. The generator and normalization, compiler text fidelity, Rust
primitive semantics, ABI, moves, memory/aliasing and storage lifetime semantics
remain trusted or separately tested. Storage markers are recognized and kept
in the graph but are operational no-ops; the register model checks value tags
and initialization, not the Rust borrow checker. Word values are represented
by mathematical naturals, and native input width constraints are required at
the boundary. The formal theorem admits arbitrary unchanged copied fields,
which in Rust are u64. No floating-point, PRNG or sampler certification follows.

Six of ten primitives now have checked textual decoders; `mh64`, `pack_pair`,
`select_rank` and `resample_one` remain on the Round 96 reviewed abstractions.
In particular the uninhabited residual `Option<!>` in `pack_pair` and pointer/
iterator contracts of the two slice functions need distinct treatment. All 378
certification gates remain open, and no registered maturity level changes.

The local proof batches can be applied consecutively with `git am` before
starting a single hosted incremental development audit. Do not treat local
replay as a hosted receipt; the atlas marks the newly staged suite pending.

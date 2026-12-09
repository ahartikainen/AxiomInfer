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

The bootstrap patch includes no completed native implementation, no numerical
FP32/64/128 certificate, and no fully verified continuous HMC/NUTS/RMHMC sampler.
Finite MH, algebraic HMC reversibility, weighted merge, SoftAbs positivity,
abstract scheduling and local identities are the intended first proofs.
Independent tests check formula examples; they do not discharge proof obligations.

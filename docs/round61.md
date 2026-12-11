# Round 61: permanent staged proof library

The complete bank 03 Actions archive closed the exploratory queue (277/277
accepted proof records). Round 60 retains that snapshot, not a native L4
certificate. Round 61 stages the accepted declarations as ordinary, importable
Lean modules under `AxIProofs/` with an `AxIProofs.lean` umbrella. There are 277
proof modules. All theorem names, definitions, and proof bodies remain unchanged;
only imports of earlier `InferBatch.*` modules are relocated to `AxIProofs.*`.
The AxiomAD-derived proofs retain their original declaration namespaces.

`verification/integrated-proofs.json` maps every new module and theorem to the
original winner, problem fingerprint, source digest, relocated source digest,
transitive proof prerequisites, and accepted axiom set. The generator and checker
require a matching original core/toolchain context and dependency-closed ledger.
No proof is promoted merely because a file was copied.

## Run the integrated audit

In Actions, select **AxiomInfer integrated proof audit**, choose the branch, and press
**Run workflow**. No workflow inputs are required. The job checks the exact source
mapping, verifies pinned dependencies, builds the required AxiomInfer core imports,
compiles all relocated modules in dependency order, compiles the umbrella, and
runs `#print axioms` on all 277 declarations from one joint import. It requires
exact equality with the previously accepted axiom sets as well as the ordinary
axiom allowlist. It uploads one evidence artifact, including intermediate logs
even on failure. The default **AxiomInfer proof batch** remains complete, with zero
pending targets; there is no need to run that workflow again for this audit.

Local equivalent from the repository root:

```sh
lake exe cache get
python -m tools.integrate_proofs check
python -m tools.integrate_proofs audit --out verification/local/integrated
```

The output directory must be fresh. After a successful local audit, an external
Lean source can import `AxIProofs` using the output `.olean` path, e.g. on Linux:

```sh
LEAN_PATH="$PWD/verification/local/integrated/olean" lake env lean MyProof.lean
```

This is an opt-in staged library, not yet part of the default `lake build`
target. The core Lean sources, Lake configuration, and original proof runner
are unchanged; the completed exploratory context therefore remains valid.
After a successful joint audit, the staged modules can be connected to the main
reference algorithms and the normal Lake library in an intentional context
transition. That transition must invalidate or recheck evidence affected by the
changed dependencies, rather than silently accepting old hashes.

## Next L4 work

1. Review the coupled RMHMC source-to-position law and guarded-run declarations
   as a connected reference chain rather than independent candidate theorems.
2. Link composition bounds to the executable numerical HMC, NUTS, SMC, VI and
   optimization drivers; check that each theorem hypothesis follows from the
   preceding implementation and each unresolved result is propagated safely.
3. Bind AxiomAD value/gradient/HVP/metric providers to actual versioned contracts,
   including range, shape, rounding, overflow and failure behavior.
4. Introduce native Rust/IR implementations and establish correspondence to the
   actual Lean reference; verify RNG, ownership, scheduling and dependency gates.

The current 59 scoped L3 claims and four broader L0 claims are unchanged. The
277 successful candidate proofs are mathematical/numerical prerequisites; their
integration alone cannot satisfy native source/IR or execution refinement gates.

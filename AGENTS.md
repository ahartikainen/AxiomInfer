# AxiomInfer agent instructions

## Mission and authority

Build a Lean-first, high-performance inference library with checked mathematical,
executable, numerical and native correspondence. HMC, dynamic multinomial NUTS
and SoftAbs RMHMC are the principal samplers; optimization, VI and SMC are
first-class families. The end product is not a theorem collection or a wrapper
around another sampler.

Read before changing code:

1. [Project direction](docs/project-direction.md): intended product, scope and
   release milestones.
2. [Local agent workflow](docs/local-agent-guide.md): how to choose work, run
   proof checks, preserve evidence and hand off a patch.
3. [Work packets](research/agent-work/packets.json): prioritized, bounded tasks
   with dependencies, acceptance criteria and pointers into the existing ledger.
4. [Verification policy](docs/verification.md) and
   [L4 campaign](docs/l4-native-campaign.md).

The live sources of truth are `verification/levels.json`,
`verification/obligations.json`, `verification/l4-coverage.json`, the generated
`verification/round93/l4-worklist.json`, and the actual source-bound audit
receipts. Work packets are routing instructions, not an additional status ledger.
Use current checked-out sources, not a stale description of a previous round.

## Non-negotiable rules

- Never fabricate evidence, silently weaken a theorem, change a frozen expected
  result to match an implementation, hide a failure, or lower a verification
  requirement. No `sorry`, `admit`, unreviewed axioms, or `native_decide` as a
  substitute for a kernel/axiom-checked proof. Audit transitive dependencies.
- Define the exact algorithm and failure semantics first; then prove properties
  of that definition, implement its reference, bound numerical error, and prove
  refinement of the actual native implementation. Work can proceed on independent
  prerequisites concurrently, but no family or backend inherits a level.
- Match input/output types, shapes, coordinate order, units, support and
  preconditions. Do not silently substitute a different NUTS/RMHMC policy,
  arithmetic format, RNG law, reduction order or diagnostic.
- Distinguish a valid algorithmic hold/rejection from invalid input, overflow,
  unresolved arithmetic, exhausted budget, missing oracle, cancellation and
  internal inconsistency. Preserve the state and random draw when refining
  precision; a bounded-rank rejection requests a new word at a new address.
- Keep existing proofs and guard expectations intact. Prefer independent suites
  and small import closures. New helpers must be reusable and address a real
  proof obligation, not just inflate proof counts.
- Do not claim L4 from a Lean build, test vectors, MIR text hashes, a handwritten
  abstraction, an AxiomAD candidate path, or a historical audit. All six gates
  for the exact certified scope and backend must be discharged and reviewed.
- Keep the dashboard generated and scope-aware. Never manually recolor a dot or
  edit a receipt. Do not change any level or close a gate just to show progress.
- Use the locked Lean/Mathlib and Rust revisions. Changing dependencies, compiler
  flags, public contracts, acceptance policy or the trust model needs explicit
  review. No unnecessary frameworks, dependencies or broad refactors.

## Local-only delivery

By default, work in a clean local branch/worktree, commit a coherent checked
slice, and produce a self-contained `git format-patch` patch for review. Do not
push, merge, open PRs, dispatch GitHub Actions, overwrite another agent's
changes, or rewrite existing history without the owner's explicit authorization.
Preserve partial/failed results separately, with an honest status.

Start with the uncompleted work packets whose prerequisites are available.
At the Round 99 baseline the first immediate targets are checked execution of
`mh64` and `pack_pair`, followed by slice/iterator contracts and checked
`select_rank` / `resample_one` executions. A later checkout may have advanced:
inspect it before choosing the next packet.

A batch is complete only when the actual changed declarations, guard results,
test commands, hashes/commit, outstanding assumptions and next actionable task
are reported. Follow the [handoff template](docs/local-agent-guide.md#handoff).

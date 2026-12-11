# Exploratory proof bank (Round 50)

This adapts AxiomAD's incremental Actions proof-batch cycle to AxiomInfer's
Lean-first development. Round 49 remains the certified source baseline.
Round 50 has 42 individually tracked targets: 13 recovered integration drafts
and 29 new theorem targets. None are imported by `AxiomInfer.lean` or counted
as an official L3/L4 promotion.

## Run the first batch

Push the patch to the branch you use for proof development. From GitHub's
Actions tab, run **AxiomInfer proof batch**, using the defaults:

- bank: `research/proof-batches/round50-bank.json`
- progress: `research/proof-batches/progress.json` (initially empty)
- shards: 16; budget: 180 minutes per shard
- `only`: empty (all unresolved targets); `force`: false

The workflow requires Linux runners, Python 3.12, Lean 4.36.0, Lake and the
Mathlib dependencies pinned in `lake-manifest.json`. The workflow installs
Lean and downloads Mathlib's cache. The existing normal Lean CI is unchanged.
Run a fresh workflow dispatch for a new attempt, rather than rerunning only
failed jobs: plan and evidence artifact names include the run attempt number.

Download the single `axiominfer-proof-batch-<run-id>-<attempt>-combined`
artifact from the workflow run, even if the workflow is red. It contains the
full plan, candidate sources, build/Lean logs, dependency and toolchain
metadata, result statuses, and the next retry ledger. Missing shards cannot
be silently marked proved. Timeouts, unresolved targets and dependency blocks
are expected exploration outcomes. GitHub cancellation or infrastructure
failure can prevent artifact upload altogether.

## Published artifact self-check (Round 51)

The collector verifies the actual downloaded combined ZIP after upload, even
when proof exploration is incomplete. GitHub may report an upload finalized
before the metadata and download endpoints are available. The read-only
verification uses the AxiomAD bounded backoff: 1, 2, 4, 8, 16, 30 and 30
seconds (eight attempts and up to 91 seconds of retry delay per endpoint).
Metadata requests time out after 20 seconds; ZIP requests after 90 seconds.
Each retry starts a fresh download. The verifier checks the artifact ID,
run ID, attempt-specific name, size, SHA-256, and the complete local evidence
file list and file hashes. Identity and integrity errors fail immediately;
no shard or combined artifact is deleted, including on exhausted retries.

## Continue with the next proof round

1. Review `combined-summary.json` and failed attempt logs. Preserve all
   verified successes in `next-progress.json`.
2. Replace `research/proof-batches/progress.json` with the reviewed ledger.
3. Revise failed proof candidates in the bank. Add new fixed theorem templates
   and their dependency IDs as more missing lemmas are identified. Keep stable
   IDs and unchanged candidates/templates for existing successes.
4. Commit the changes and dispatch again. Previously proved independent targets
   are skipped. A previously proved prerequisite may be rechecked to recreate
   its compiled module on a new runner. Context changes invalidate evidence;
   changing a theorem or candidate invalidates its dependent targets as well.
5. Integrate successful results into the normal Lean library only after human
   review of their mathematical statements, dependencies and scope. Run the
   existing source/proof/registry checks before claiming any maturity change.

New bank entries can be prepared during an active run, on a separate commit.
Do not change the checked-out source of an active run or combine evidence
from different plans. The workflow checks committed candidates; it does not
invent proofs, call an LLM, open PRs, or write back to the repository.

## Local usage

```sh
python -m unittest discover -s tests -p test_proof_batch.py -v
python tools/proof_batch.py plan --shards 1 --only rational-point-exact-iff --out /tmp/infer-plan.json
python tools/proof_batch.py run --plan /tmp/infer-plan.json --shard 0 --out /tmp/infer-evidence/shard-0 --budget-seconds 300
python tools/proof_batch.py collect --plan /tmp/infer-plan.json --artifacts /tmp/infer-evidence --out /tmp/infer-combined
```

Each manifest entry defines a unique ID, unique Lean module, fixed statement
and declaration template, theorem names, dependencies, candidate proof-slot
bodies and per-candidate timeout. Axioms are checked for each named theorem
against the existing classical allowlist (`propext`, `Classical.choice`,
`Quot.sound`); `sorryAx` and other unexpected axioms are rejected. The runner
compiles candidates with warnings as errors, and only accepted compiled
modules are made available to subsequent dependent problems. Independent
components can run in parallel; the initial coupled RMHMC component is large
and deliberately stays on one worker. This can leave downstream tasks blocked
by an early failed proof. Split the graph further when intermediate results
have been integrated into the stable library.

The ledger is trusted evidence from reviewed runs of this repository, not a
cryptographically signed external attestation. The exact context hash covers
Lean library sources, the toolchain and dependency lock, proof runner and
baseline auditor. Per-problem fingerprints cover rendered candidate source,
fixed templates and transitive prerequisites. The collector checks source
and log hashes, accepted axiom reports, toolchain revisions and completion
markers. It does not sandbox arbitrary Lean tactics or establish theorem
meaning from a kernel type hash. Only run reviewed, trusted candidate code.

## Round 51 retry of run 48665381488, attempt 1

The returned combined evidence contains 33 proved, four unresolved and five
blocked targets. The original collector was replayed against the reconstructed
Round 50 source and exactly reproduced the returned ledger. All 33 accepted
records are retained in `progress.json`. The four unsuccessful candidates
have been revised, including the missing Classical scope in one statement.
With default settings the plan selects the nine unresolved/blocked targets
and eight necessary previously proved prerequisites; it skips the other 25.
These revised candidates require a fresh Lean Actions run before they can be
recorded as proved. The self-check is separate from Lean's proof context, so
its implementation does not invalidate retained proof evidence.


## Round 52: collection success is independent of proof success

As in AxiomAD, a successfully collected batch may contain unresolved, blocked,
budget-exhausted or failed-build proof targets. The Actions collector now uses
`python -m tools.collect_proof_batch` and records both `collection_status` and
`proof_batch_status` in `collection.json` and the Actions job summary. All
available reports and retry records are retained. The collector succeeds when
all shard evidence is collected, even if the proofs are incomplete. If some
shards are missing or contain only setup diagnostics, it publishes a `partial`
collection (never marks those proofs as proved). No available shard evidence
for a nonempty plan, or invalid audited evidence, remains a collection error.
Invalid plan/context, collection I/O errors, and actual artifact self-check
failures are not suppressed. The combined upload is still attempted on errors.
A zero-work plan is a valid successful collection.

The original strict local command `python tools/proof_batch.py collect` still
returns nonzero when proofs are incomplete, and solver jobs may remain red.
The Actions collection entry point does not change `tools/proof_batch.py`, so
its conservative proof-context hash and Round 51 progress ledger are unchanged.
The independent post-upload self-check and bounded retry schedule are unchanged.

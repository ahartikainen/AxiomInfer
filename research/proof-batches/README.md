# Exploratory proof bank (Round 50)

This adapts AxiomAD's incremental Actions proof-batch cycle to AxiomInfer's
Lean-first development. Round 49 remains the certified source baseline.
Round 50 has 42 individually tracked targets: 13 recovered integration drafts
and 29 new theorem targets. None are imported by `AxiomInfer.lean` or counted
as an official L3/L4 promotion.

## Run the first batch (historical Round 50 instructions)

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

## Continue with the next proof round (historical manual ledger workflow)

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

## Round 53: cumulative banks and readable artifacts

The default workflow manifest is now `research/proof-batches/bank.json`.
Like AxiomAD, the bank catalogue is additive: `index.json` lists the
component bank manifests, `current.txt` identifies the active aggregate,
and `l4-bank-01-index.json` indexes the new native-prerequisite candidates.
Keep the original Round 50 bank and successful problem IDs. To extend the
catalogue, add `l4-bank-02-index.json` (or later) to `index.json`, place its
fixed templates in the corresponding bank directory, and run:

```sh
python -m tools.proof_bank build
python -m tools.l4_coverage
```

Commit the manifests, templates and regenerated aggregate together. The
planner rejects stale aggregates, duplicate IDs, missing prerequisites and
cycles. Existing candidate/template fingerprints and the underlying proof
context do not change merely because another bank is added. Revise failed
candidates in their component bank, not the generated aggregate; regenerate
it before the next dispatch. Keep the reviewed progress ledger cumulative.
The original `tools/proof_batch.py` CLI default stays on the historical
Round 50 bank to preserve its proof-context hash; pass `--manifest
research/proof-batches/bank.json` for the whole programme when using it locally.
The Actions default already uses the cumulative bank.

Artifact names follow AxiomAD's sanitized commit-subject convention:

```
axiominfer-proof-batch-<subject-slug>--<12-char-commit>--<run-id>-<attempt>-combined.zip
```

The plan and shard artifacts use the same prefix (`-plan`, `-s0`, etc.).
A slug is at most 64 ASCII characters. The verifier derives the prefix again
from the checked-out Git commit, checks the plan commit, and verifies the exact
published ZIP and all file hashes with the unchanged bounded retry schedule.
The combined job succeeds even with unresolved or blocked mathematical
proofs; invalid evidence, exhausted artifact retrieval, and missing-all
shards remain visible infrastructure failures. Do not mix artifacts from
multiple runs or attempts. The original legacy combined-name verification
API remains supported for previously returned bundles.

### Whole-library L4 programme

`verification/l4-coverage.json` records every scoped claim and obligation from
`verification/levels.json` and `verification/obligations.json`, their groups,
actual reference source files, and six explicit required gates per scope.
`python -m tools.l4_coverage --out /tmp/coverage.json` validates the inventory
and reports open gates and available bank candidates. `--require-l4` fails
until the native proof verifier is implemented. The coverage summary is
included in each new combined Actions artifact.

Bank 01 adds 88 exploratory candidate theorems in 12 groups. They target
complete result/failure contracts, integer and interval boundaries,
checkpoint/trace composition, immutable tapes, logical random addressing,
finite kernel algebra, HMC and NUTS execution, SoftAbs metrics, optimization,
VI and SMC. Generic lifting theorems are conditional on independently proved
native step refinements and are not themselves Rust correspondence proofs.
All 63 scopes and 32 existing obligations are catalogued; there are 378 open
scope gates. The 59 scoped L3 claims and four broader L0 claims are unchanged.
The broad RMHMC, optimization, VI and SMC families still need completion of
their actual mathematical/numerical contracts. Rust source/IR, AxiomAD and
FloatSpec integration, RNG, CPU serial correspondence, and later optional
parallel/GPU/hybrid correspondence still require concrete implementations and
proofs. No native L4 is awarded by passing this bank. The registry prevents
silent omission of a new scope and rejects attempts to mark an unimplemented
native gate as verified. It is not a native verification engine.

Develop additional problem banks against the current scope gaps and the
actual implementation as it appears, rather than inventing generic theorems
that merely assume the desired native result. Preserve all successful
candidates and return only the combined ZIP after each Actions run.

When running a subset, prefer the cumulative manifest with `--only` (or the
Actions `only` input). It retains progress for all previously known targets.
Do not replace the cumulative ledger with the output from an isolated
manifest that omits other bank IDs.

## Round 54: `current` and versioned retry snapshots

Like AxiomAD, **leave the Actions manifest input at `current` and the
progress input empty**. `current.txt` now selects a generated retry descriptor
(`l4-bank-next-01.json` initially). That descriptor pins a versioned cumulative
ledger (`l4-bank-progress-01.json`) by SHA-256, the full bank and template/candidate
fingerprints, the Lean verification context, and the exact unresolved,
prerequisite-replay and skipped sets. The initial version migrates the existing
33 records from `progress.json` without running any additional Lean proofs.
`progress.json` remains a historical compatibility input, not the Actions
progress default. The existing strict proof runner is unchanged; the descriptor
resolves to the full bank and pinned ledger rather than physically copying a
subset of theorem definitions. The generated plan schedules only unresolved
or explicitly forced targets and their required predecessors, with dependency
closure and all other known successes retained.

To update after receiving a combined ZIP, make sure the Git commit of the run
is in the local repository, edit any failed candidates or add component banks,
then run:

```sh
python -m tools.proof_bank build
python -m tools.proof_batch_resume prepare --evidence /path/to/combined.zip
```

`prepare` imports each evidence archive by replaying its collector and checking
its original plan, sources, accepted audit logs and generated ledger against an
exact detached Git worktree. It merges only source/context-matching records;
a missing, blocked or failed recheck does not erase previously valid evidence.
The original archives should be kept. Imported evidence remains exploratory;
this is not a new kernel audit, a signature verification, or promotion to L4.
Archives require the historical Git commit and compatible runner schema;
missing commits or invalid evidence fail closed. Multiple `--evidence` inputs
are supported. To change only the bank or repair candidates without new run
results, simply omit `--evidence`. Historical progress, retry and attempt-history
JSON files are preserved as separate numbered snapshots. `prepare` updates
`current.txt` by default; `--no-set-current` allows preparation without activation.

Commit the full bank, all new snapshots and the pointer together. An edited
bank, changed verification context or corrupt ledger cannot silently use a
stale retry descriptor. `python -m tools.proof_batch_resume prepare` regenerates
the retry after intentional bank/context changes. This leaves `only` and `force`
available for debugging. An explicit full-bank manifest may still be run with
an explicit progress override; an active retry already pins its own state.
The original `tools/proof_batch.py` CLI retains its historical defaults for
reproducing old plans. To plan the current batch locally use:

```sh
python -m tools.proof_batch_resume plan --out /tmp/plan.json
```

The initial Round 54 plan matches Round 53: 130 bank entries, 33 previously
proved, 97 unresolved/new targets, ten rechecked prerequisites, 23 skipped,
107 selected, and 16 shards. No additional theorem claims or proof-context
changes are made by this orchestration update.

## Round 55: Bank 02, portable AxiomAD proofs and the native dependency plan

Bank 02 is additive: 100 targets (35 source-exact winning AxiomAD mathematical
lemmas and 65 newly authored AxiomInfer candidates). The AxiomAD sources are
from Actions run 48660831170 attempt 1, commit
`371fc331b254610f6715d9e3c118af8c18eb84ef`. Each selected winner imports only
Mathlib, and the archive records the same Lean 4.36.0 and Mathlib revision as
AxiomInfer. `l4-bank-02-aad-provenance.json` records its exact original source
SHA-256, theorem names/type hashes, original axiom audit, source archive and
shard path. `test_l4_bank02.py` checks the source-exact replay candidates.
**No AxiomAD proof record is inserted into the AxiomInfer progress ledger.**
The imported source is a candidate that must be kernel-checked here. Source
hashes, original evidence and numerical error lemmas are not native L4
certificates.

New reference tasks cover all 13 work groups, including the finite-state
minorization/contraction chain, real AD provider/model binding, coordinate
error transport using the imported finite-sum and product error lemmas,
checked integer arithmetic, address packing and restart, shape-checked tape
access (including empty arrays), parallel snapshot/ownership, certified planner
admission, HMC energy/step-size, NUTS weights, RMHMC implicit residuals, SMC
normalization/ancestry, optimization and VI errors. Assumptions of each
mathematical statement remain explicit. Newly proposed executable functions
live in exploratory templates only. They are not yet real native functions.

`verification/l4-workplan.json` records the remaining work for all 32 research
obligations. Bank 02 provides planned prerequisite targets for 31 of them.
B02 is blocked on actual native implementations, proof and accuracy gates,
and measured benchmark evidence; it is not a Lean theorem to be fabricated.
`verification/axiomad-reuse.json` identifies potential reusable AAD numerical,
AD, reduction, tape and source/IR contracts by recorded Git blob identities
from the archived run plan. This inventory is not a checked AAD dependency.
Obtain the actual provider source at that revision, audit the exact theorem
scope of used operations and bind the actual graph/data/parameter ordering,
derivative order, formats, failure semantics and ABI to AxiomInfer. Do not
copy an AAD native certificate into AxiomInfer without the adapter and exact
source/build/refinement evidence. Algorithm-level measure laws, RNG, native
sampler execution and backend-specific obligations remain AxiomInfer work.

The 63 scopes still have six open L4 gates each; the 59 scoped L3 and four
broader L0 entries are unchanged. This is a gate inventory, not a count of
independent missing theorems. CPU serial is the first native target. Parallel,
GPU and hybrid require distinct checked implementation evidence. Benchmark
and SBC validation never substitutes for the native proof obligations.

The next numbered `current` snapshot is prepared without new run evidence;
it retains the 33 previously reviewed records from snapshot 01. The old
workflow remains pinned to its own checkout. After receiving the in-flight
Bank 01 result, import it at the exact historical commit and regenerate the
next snapshot with `python -m tools.proof_batch_resume prepare --evidence ...`
before dispatching, to avoid repeating now-solved tasks. The previous
snapshots and candidate fingerprints are preserved. No library source,
Lean runner, toolchain or verification context change is required.

## Round 56: Bank 01 evidence, retry and safe shard cleanup

Round 54 Actions run 48698769511 attempt 1 provided complete evidence for
all 16 planned shards. Its replay returned 87 proved attempts (including 10
replayed prerequisites), 14 unresolved and six blocked. Combined with 23
previously skipped successes, the cumulative accepted ledger has 110 entries.
The local reconstruction matched the archived plan and replayed all collection
outputs exactly except the remote commit identity; the remote Git object was
not available. This provenance limitation is explicitly recorded in attempt
history 03. As usual the records are exploratory, not native L4 certificates.
All 14 failed candidates have been revised without changing their statements;
12 passed targeted local Lean compilation and axiom checks, while the two
coupled RMHMC candidates still require official runner verification.

Snapshot 03 advances `current` to Bank 02 plus the pending Bank 01 retries:
230 total targets, 110 retained, 120 unresolved or new targets, ten rechecked
prerequisites, 100 skipped, and 130 scheduled across 16 shards. Locally
checked candidates are deliberately not inserted into the Actions ledger.

The `cleanup_shards` input defaults to true. Only the collector has
`actions: write`. It verifies the published combined artifact using the
existing bounded API retries, then lists exact current-attempt shard IDs,
checks each identity and downloads each shard by ID to compare every file
against the combined archive's verified local contents. Every expected shard
must pass preflight before any deletion. Mathematical failures are included
in complete evidence and do not prevent cleanup. Partial or invalid evidence,
verification failure, or disabled cleanup preserve the shards. The plan and
combined replacement are never deleted; other attempts and unrelated IDs are
excluded. A receipt is emitted to the job summary, with per-ID progress and
any uncertain deletion recorded. Cleanup is a post-publication step: the
verified combined ZIP remains available if a deletion API request fails.

## Round 57: AxI short names, remove verified plan, and retry Bank 02

Use AxI (AxiomInfer) and AxA (AxiomAD) as project abbreviations. The Actions
workflow is named `AxI proof batch` and current artifact names start with
`AxI-proof-batch-`; Lean module names, the repository, and historical archived
artifact names are not renamed. The historical verifier fallback still accepts
old run-ID-based names when called without a checkout prefix.

The default `cleanup_shards=true` also removes the redundant current-attempt
plan artifact after verifying that its two files, `plan.json` and
`l4-coverage-summary.json`, match the published combined ZIP exactly. All
expected shards and the plan must pass identity, digest and full file-content
preflight before the first deletion. The plan is deleted last. A complete
zero-work run deletes only the plan. Partial or invalid evidence, disabled
cleanup, failed verification, missing intermediates, or a mismatch preserve
all intermediates at preflight. A subsequent API deletion failure is recorded
with any already-completed deletions. The combined artifact is never deleted.

Round 56 Actions run 48702510588 attempt 1 collected all 16 shards: 124 proved
attempts (including ten replayed prerequisites), five unresolved and one
blocked. Together with 100 skipped successes, the cumulative ledger has 224
of 230 targets. The uploaded standalone plan's two files match the combined
archive byte-for-byte. The archived results were replayed against the local
Round 56 reconstruction: every plan field except commit identity matched, and
all four collection outputs matched exactly. The remote Git object is not
available locally, as recorded in history 04.

Snapshot 04 retains 224 records; it selects six outstanding targets and ten
required prerequisites across five independent shards, skipping the other
214 targets. Five candidates were revised without changing their theorem
statements. Three of the revised candidates passed local Lean kernel and axiom
checks (HMC zero shears, adapter wrong output shape, and SMC resampling error).
The ESS scale and coupled position box candidates and the blocked search
soundness theorem still need official verification. The local checks do not
promote any native L4 claim or change the verification context.

## Round 58: compact manual launch and compositional L4 Bank 03

The manual **AxI proof batch** form exposes only `manifest` (default
`current`), so the mobile dialog no longer contains six advanced fields.
The ordinary dispatch uses 16 shards, 180 minutes per shard, incremental
selection, and verified cleanup of both plan and shard artifacts. Advanced
options remain available through `workflow_call`; a caller must grant
`contents: read` and `actions: write` for published artifact verification
and cleanup. An explicit reusable-call `cleanup_shards: false` is respected;
an absent manual cleanup input defaults to true. For example, a separate
caller workflow can use:

```yaml
jobs:
  proofs:
    permissions:
      contents: read
      actions: write
    uses: ./.github/workflows/proof-batch.yml
    with:
      manifest: current
      shards: '8'
      budget_minutes: '120'
      cleanup_shards: false
```

Bank 03 adds 47 targets across all 13 registered proof groups. In particular,
it builds on the accepted finite-kernel signed-measure contraction and the
AxA finite sum and multiplication error lemmas to obtain finite stationary
perturbation, observable and normalized-weight error bounds. Other targets
cover explicit scalar leapfrog error propagation, capped tree and RNG
semantics, implicit contraction residual certificates, inexact optimization,
variational estimator error, certified AD interface uniqueness, cache key
identity, schedule-independent batches and checked native-interface domains.
The targets are scoped prerequisites, not global L4 certificates. For example,
the stationary error bound requires an invariant finite reference kernel with
an explicit minorization, a normalized input distribution, a uniform rowwise
L1 error and a stationary law for the perturbed kernel. No universal mixing
or continuous rounded-state stationarity is claimed. Scalar leapfrog bounds
do not replace vector/matrix or implementation-specific floating-point
correspondence. The native backend and AxA provider binding are still open.

The new bank is additive: the current descriptor retains the 224 existing
accepted Actions records, adds 47 unresolved targets and retains the six
outstanding Round 57 targets. Previously accepted dependencies needed to
compile new statements are replayed. Local Lean checks are not automatically
promoted to the Actions ledger. The normal Lean library, official L3/L4
registry, and proof runner/context are unchanged.

## Round 66: restore full project names

New Actions runs use `AxiomInfer proof batch` and the
`AxiomInfer-proof-batch-<subject>--<sha>--<run>-<attempt>` artifact prefix.
Provider and integration workflows likewise use AxiomInfer in their titles
and artifact names. Historical archive filenames and Lean imports are
unchanged. The legacy run-ID-only verifier remains available for historical
artifacts. Verification context, completed proof ledger, and cleanup
semantics are unchanged.

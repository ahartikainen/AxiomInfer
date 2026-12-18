# Local agent workflow

Start at the repository root with [AGENTS.md](../AGENTS.md). Use this guide for
one coherent proof/implementation batch. The goal is to deliver useful,
checkable progress as quickly as possible without eroding the proof policy.

## Choose a work packet

The machine-readable [packet list](../research/agent-work/packets.json) is a
navigation map, not a second registry. Each packet has a stable routing ID,
phase, priority, prerequisites, links to major obligation IDs and its own
concrete deliverables. `requires` lists packet deliverables needed before
integrating this packet; exploratory mathematical work can start earlier.
Tasks in independent worktrees can use the same baseline. The packet order is
a priority suggestion, not a requirement to serialize all mathematics.

1. Check the actual branch, commit and working tree. Read any more-specific
   instructions under directories being edited. Never discard changes.
2. Read the relevant source files and its current audit results. Derive which
   packet deliverables remain unsatisfied; the packet list has no checked/pass
   status. Cross-reference the existing gate and acceptance registries.
3. Pick one bounded slice and identify exact theorem/definition names, target
   obligation/gate IDs and scope, assumptions and expected I/O. Search for
   existing lemmas before authoring new ones. If a necessary premise is not
   available, prove a reusable prerequisite or report the missing contract;
   do not assume the postcondition.
4. State the intended change and proving strategy (a few lines are enough).
   Prove as many related independent properties as can actually be checked.
   Prioritize closure and composition lemmas over redundant theorem counts.
5. Keep modules, imports, fixtures and tests local to the packet where possible.
   For independent agents, assign non-overlapping files/suites and a single
   integration owner for shared registries, runner lists and generated views.
   Use separate branches/worktrees or explicit file ownership. Coordinate
   shared interfaces before altering them.

Example read-only selection (Python 3.12, from repository root):

```sh
python -c "import json; d=json.load(open('research/agent-work/packets.json')); print('\n'.join(p['id']+' '+p['title'] for p in d['packets'] if p['priority']=='now'))"
python -c "import json; p=next(x for x in json.load(open('research/agent-work/packets.json'))['packets'] if x['id']=='MIR-MH'); w=json.load(open('verification/round93/l4-worklist.json')); print('\n'.join(g['id']+' '+g['requirement'] for g in w['gate_tasks'] if set(g['obligations']) & set(p['obligations'])))"
```

Update packet references when registry IDs or source locations change; the
small `test_agent_work_packets.py` regression checks navigation coverage and
acyclic dependencies, not proof validity. Do not copy proof status into packets.

The second command gives candidate gates to inspect, not the set the packet
will close. A task may support many gates without completing any. Use
`verification/levels.json` for current scope claims,
`verification/obligations.json` for family obligations,
`verification/l4-coverage.json` and `verification/l4-workplan.json` for the
existing campaign, `verification/axiomad-reuse.json` for unbound dependency
candidates, and `verification/pre-rust/deferred-cases.json` plus
`acceptance-review.json` in the same directory for frozen acceptance cases.

## Prepare and check the environment

The following commands are repository-relative. Use WSL/Linux or a configured
Windows Elan, Python and Rust environment; use `py -3.12` on Windows if needed.
Keep the existing Lean version and package revisions from `lean-toolchain`,
`lake-manifest.json` and `lakefile.lean`. See [README](../README.md) for the
bootstrap. Install the pinned toolchains and cached Mathlib dependencies only
if missing. The native audit currently targets pinned Rust 1.100.1 release
MIR from x86_64-unknown-linux-gnu; match the actual current native audit
rather than substituting a compiler or target and rebasing its golden file.

```sh
git status --short
git rev-parse HEAD
lean --version
lake env lean --version
lake exe cache get
rustc --version --verbose
python --version
```

Do not run `lake update` or change locks to repair a missing environment.
If a toolchain/cache/pin is unavailable, report it as a blocker; do not claim
that authored code compiled. For iteration, use `lake env lean PATH_TO_FILE`
with its imports already compiled and an appropriate local `LEAN_PATH`;
it is not a replacement for a clean import-closure replay.

## Proof plan and execution

A standard deliverable is an exact definition/interface, theorem statements
and proofs, a demonstration that the actual entry point uses that definition,
and executable guards. For new source modules:

- Start with the smallest meaningful all-input theorem: type/range, success
  and failure characterization, termination/fuel, invariant, semantic
  refinement, then composition. Show directions of implication and
  counterexamples where a hypothesis is dropped.
- Use the established namespace and avoid unrelated shared imports. In native
  work read the real function/MIR, account for every relevant block/instruction,
  and prove that the *accepted decoded program* executes to the reference.
  Distinguish traps, domain errors and ordinary enum/Option outcomes.
- Retain the frozen independent vectors; generate new expectations by a
  genuinely independent rational, big-integer or analytic model. Include edge
  widths, zero/maximum/overflow, invalid/malformed, exact tie, loop termination,
  and adversarial mutation cases relevant to the contract.
- Compile staged proof modules with warnings as errors. Use the actual
  `#print axioms` inventory and the existing verifier: only the reviewed
  foundation axioms are permitted. Kernel proof, guarded computation,
  statistical test and compiler observation are distinct evidence.
- Register a new independent suite in `tools/hosted_pre_rust.py` REFERENCES,
  and in the matrix in `.github/workflows/development-audit.yml` when the suite
  follows the existing staged reference convention. Follow
  `tools/round99_cases.py`, `tests/round99/WordProgram.lean`,
  `verification/round99/fixtures.json` and
  `tests/test_round99_word_mir.py` for current examples. Generators must
  reproduce exact fixture text/JSON with unique case IDs, and new theorem
  names must be fully inventoried. Review the small runner/test changes
  together; do not rewrite old plans just to register a suite.
- A proof-bank winner is exploratory until integrated with the actual
  specification and audited at its source revision. Prefer the existing
  proof-bank and collection tools when a genuinely exploratory batch is
  needed; do not treat all candidate scripts as successful declarations.

### Checks for a staged reference suite

Use the concrete suite key from `tools/hosted_pre_rust.py`. Example replay
of the existing Round 99 suite:

```sh
python -m tools.hosted_pre_rust run --suite round99-word-mir --out local-audit/round99 --budget-seconds 3600 --module-timeout 600 --guard-timeout 600
```

Choose a **new output directory** on each replay. The runner verifies pinned
package checkouts and uses only its fresh project closure and pinned package
builds. It requires the Mathlib cache even for a core-only suite. The output
contains logs, exact derived sources, plans and `report.json`. Read final
status, context check and axiom inventory; a partial shard may not count.
The budget above is an example, not a mandated cutoff; set a finite realistic
budget for the machine and split genuinely independent work if needed.

A local run is not hosted evidence. Commit the intended slice locally before
the clean final replay so its identity refers to the tested code; record
source hashes and uncommitted changes if an earlier trial differs. If checks
fail, fix and create an updated local patch, or report only the checked subset
and preserve failed candidates outside the claimed passing inventory.
Do not fabricate GitHub run or attempt IDs. If only a focused Lean-core check
is possible, record the exact executable, import closure, guard and axiom
commands and omit any claim of passing the complete hosted runner.

### Regression and registry checks

Run the checks relevant to changed files, then the full checks for integration
when possible. These commands are present in the Round 99 checkout:

```sh
python -m unittest discover -s tests -p test_agent_work_packets.py -v
python -m unittest discover -s tests -p test_round99_word_mir.py -v
python -m unittest discover -s tests -p test_hosted_pre_rust.py -v
python -m unittest discover -s tests -p test_verification_progress.py -v
python -m tools.l4_native_plan check
python scripts/update_verification_progress.py --check
lake build
python tools/audit_proofs.py
python -m unittest discover -s tests -v
```

After a genuine registry/suite modification, regenerate the affected output
using the existing generator and test its determinism. The Round 93 L4 plan
uses `python -m tools.l4_native_plan generate`; use that only for intentionally
reviewed input source/registry changes, not to wash away unexpected drift.
Regenerate the atlas with `python scripts/update_verification_progress.py`
then use `--check`. The current native verifier does not accept L4
registrations. See [atlas maintenance](../research/progress/README.md).

For changes to native code, run the pinned Cargo format, clippy, debug/release
tests and the existing source-bound native audit/MIR bridge as invoked by the
development workflow. Do not change an expected MIR digest to make an
unreviewed semantic change appear equivalent. Rust fixtures alone cannot
discharge native semantic obligations.

## Verification levels and evidence

Use the six gate names in the generated worklist:
`reference-completeness`, `numerical-completeness`, `native-source-ir`,
`native-refinement`, `transitive-dependencies`, `build-attestation`.
Review the actual definition, theorem hypotheses, execution contract and
source, toolchain and dependency identities. Never invent completion dates,
percentages or passing counts. Record exact checked theorem/guard sets;
duplicate statements and correlated inventories are not summed as progress.

For every new claim write the precise property, input domain, return/failure
behavior, trusted premises and known counterexamples or exclusions. A
conditional theorem is useful if it identifies the actual undischarged
premise. Open gates remain open without the required reviewed evidence.
Distinguish these report states: authored/unverified; locally kernel-checked;
locally guard-tested; axiom-audited; hosted fresh; hosted reused; reviewed
registered scope. A skipped, timed out or failed check is none of the passing
states. Existing successful evidence is reusable only under the current
fingerprint and ancestry policy.

If full validation cannot finish, record the exact incomplete subset and
reason. Keep logs/receipts in local ignored or external output directories, not
large checked-in build artifacts. Before claiming unchanged suite reuse,
compare fingerprints under the same Python environment with the existing
incremental driver. See [incremental replay](round94.md). Never bypass its
checks, copy an old receipt into a new identity, or record local results with
the hosted atlas recorder.

## Handoff

For each batch provide a short durable report:

```text
Packet / subset:
Base commit and local commit / tree:
Changed paths (and why):
Claim and precise domain:
Related scope/gate/obligation/acceptance IDs:
Theorem declarations (fully qualified names):
Guards (IDs, independent oracle and mutation coverage):
Checks (exact command, version, result, log/receipt location):
Untested, failed or timed-out checks:
Assumptions / trusted dependencies / excluded behavior:
Registry and generated-output changes (or explicitly none):
Patch filename, SHA-256, application order:
Next actionable proof / blocker:
```

Review `git diff --check` and the staged diff; commit only intended sources,
deterministic fixtures, docs and generated views. For example, when a single
coherent local commit contains the batch:

```sh
git status --short
git diff --check HEAD^ HEAD
git format-patch -1 HEAD --stdout > ../axiominfer-NNNN-topic.patch
```

Validate application against the declared base in a separate clean disposable
worktree; report conflict/failure rather than force-applying. If the owner
plans a stack of local rounds, each patch applies after the previous commit.
Supply both `git am ../storage/downloads/FILENAME.patch` (Termux) and
`git am ./FILENAME.patch` (local file), plus necessary base/order and actual
validation. Stop after the requested batch or time/resource budget. A new
owner request can authorize the next batch; do not push or dispatch workflows.

When the owner explicitly authorizes hosted verification later, the existing
[AxiomInfer development audit](https://github.com/ahartikainen/AxiomInfer/actions/workflows/development-audit.yml)
defaults to incremental; the independent full mode is required for release
review and changed trust policy. Collect a single
`zip-AxiomInfer-development-evidence-<run-id>-<attempt>` archive and preserve
failures, origin identities and separate fresh/reused counts. Re-run failed
jobs only under the existing provenance rules. Use the documented
`--record-run` process only for an actual successful matching hosted run.

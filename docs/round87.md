# Round 87 — consolidated hosted pre-Rust replay

This round changes the verification infrastructure, not an inference algorithm,
fixture expectation, theorem statement, or certification level. It addresses
local wall-clock limits observed while replaying the registered reference
conformance groups. Round 86 had 87 outstanding cases out of the three
heavy groups; the hosted audit deliberately replays all 91 cases, including
four previously passed VI guards, for consistent fresh evidence.

## Run once

Apply Round 87 after Round 86, push the branch, then open **Actions →
AxiomInfer development audit → Run workflow** and select that branch. No
manual inputs are required. The existing Gaussian provider job remains
unchanged. The Actions workflow does not modify the repository or promote
certification levels.

The hosted replay matrix runs these independent suites:

| Suite | Registered guards | Reference guards | Theorems |
|---|---:|---:|---:|
| VIRun | 17 | 0 | 0 |
| Adaptive | 41 | 0 | 0 |
| Spectral | 33 | 0 | 0 |
| round82 | 0 | 264 | 45 |
| round83 | 0 | 703 | 73 |
| round84 | 0 | 326 | 70 |
| round85 | 0 | 596 | 59 |
| round85-adaptive | 0 | 82 | 5 |
| round86 | 0 | 197 | 35 |
| **Total** | **91** | **2168** | **287** |

A separate job runs the complete Python regression suite. Up to four replay
matrix jobs run concurrently, subject to runner availability and account
limits. Each has a 350-minute job limit, a 30-minute install step, a
305-minute replay step (300-minute internal execution budget), and time to
upload results. Individual Lean processes have a 40-minute upper bound,
clipped to the remaining internal budget. These are limits, not predicted
run durations. The earlier Gaussian provider job keeps its existing budget.

## Evidence and retries

* The runner verifies the pinned Lean kernel and all lockfile package
  revisions, rejecting tracked dependency changes. It creates a fresh
  project import closure in an isolated output directory. Only the pinned
  external package caches are reused. Existing historical core warnings
  are logged; staged reference modules, guards and axiom queries run with
  warnings as errors.
* Heavy registered guards run in exact shards of up to four cases. Every
  non-guard line and selected original guard remains unchanged. A failing
  or timed-out shard does not stop independent later shards. A failed
  dependency build blocks only its suite. Staged reference suites replay
  the complete generated fixture and audit their declared theorems; only
  standard Lean axioms are admitted.
* Reports are written atomically after each command, and contain the commit,
  workflow run/attempt, source/fixture hashes, dependency hashes, compiler
  artifact hashes, exit codes, exact derived sources, and log hashes.
  Controlled timeouts still perform a final source/toolchain context check.
  Partial logs without that final check are available for diagnosis but are
  not counted by the collector as verified cases.
* The summary job runs even if other jobs fail. It checks each suite's
  receipt against the checkout and actual uploaded logs, rejects missing,
  altered or inconsistent evidence, and writes `summary.json` and
  `summary.md`. A failed shard contributes zero passing cases even if some
  of its guards ran before the failure. The collector does not execute or
  authenticate arbitrary uploaded oleans; compiled artifacts are excluded
  from the upload, and receipt hashes document this trusted workflow run.
* Use **Re-run failed jobs** within the same workflow run if necessary.
  Successfully completed jobs need not be repeated; their valid receipts
  from the same commit and run ID remain usable. Failed suites rebuild their
  closure and rerun their guards from scratch. No cross-run or cross-commit
  artifact reuse is permitted. A new suite receipt replaces the earlier
  receipt for that suite in the same run. The summary records the attempt
  from which each accepted receipt originated.

For Round 87, `AxiomInfer-pre-rust-summary-<run-id>-<attempt>` contains the
summary and per-suite receipts; the Gaussian provider is separate. Starting
with Round 88, download only `AxiomInfer-development-evidence-<run-id>-<attempt>`
(see [Round 88](round88.md)). If a job is killed before uploading, its missing
evidence remains explicitly incomplete.

## Interpretation

A fully passing consolidated summary would establish fresh evidence for these
91 registered cases and 2168 staged reference guards, plus 287 staged theorem
axiom audits, on that commit. It does not freshly replay the other 946
registered cases, discharge the 26 deferred acceptance specifications,
close the 126 reference/numerical certification gates, or certify any native
Rust implementation. A passing test run is not a proof of general continuous
transition invariance, convergence, or machine refinement.

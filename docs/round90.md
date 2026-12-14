# Round 90: isolate VI timeouts and consolidate artifacts safely

Round 89's hosted audit compiled all 37 VIRun dependencies and checked all
13 eager-equivalence theorems. Shards 0001 and 0003 hit the 2,400-second
wall-clock limit; the other three passed. A timeout does not identify which
of the four expressions in that shard stalled. It is not a counterexample.
The eager implementation did not eliminate the observed timeout.

## Exact tests and diagnostics

Keep all 17 registered VIRun guard expressions, inputs, expectations, and
proof sources unchanged. The hosted runner now creates one process per
registered VI guard, with case ID, start/end timestamps (elapsed seconds),
exit code, and live child output. A 30-second heartbeat reports elapsed
wall time and child-log bytes even if Lean has not emitted output. Each
case has a 600-second hosted guard budget; all later cases still run unless
the overall suite budget is exhausted. Other suites retain their budgets.

After the exact guards and axiom audit, failed or timed-out VI cases receive
a separate bounded `lean --run` diagnostic (180 seconds per case, within the
suite budget). The generated source retains the frozen initial state,
schedule, and final predicate. Its instrumented runner invokes the same
eager gradient, batch and update functions and snapshots state coordinates.
It prints each iteration, input/output, batch/gradient collection, location
update, log-scale or log-diagonal update, and full-rank lower-factor update,
with elapsed time. The empty-batch rejection fixture uses its original Boolean
expression directly. An instrumented run changes the evaluation context and
may alter performance; its result is NOT a substitute for the exact guard.
The receipt independently hashes the generated source and diagnostic log.

The exact mathematical expectations in the eight unresolved cases are:

| Learning rate | Steps | Mean-field and full-rank location multiplier |
| --- | ---: | ---: |
| 1/4 | 3 | 27/64 |
| 1/4 | 6 | 729/4096 |
| 1/2 | 3 | 1/8 |
| 1/2 | 6 | 1/64 |

The target is standard Gaussian, with symmetric fixed noise. The initial
mean-field location is 2; the full-rank location is (2, -1), and the scale
parameters and lower-factor entries in the assertions stay at zero. These
are small computations, not a large inference workload. Potential causes
include repeated exact rational/interval work or evaluation of nested state
functions. No root cause is asserted until the individual traces identify it.
Do not replace multi-step guards with one-step checks, change precision,
weaken the final predicate, or classify a timeout as a pass. A future proved
step/materialization equivalence or a demonstrably identical executable
predicate may support a better test execution path.

## One archive, separate verification status

Run **AxiomInfer development audit**, with no new inputs. The combined
artifact is `zip-AxiomInfer-development-evidence-<run-id>-<attempt>`.
A separate verification gate stays red when any required test or proof
is incomplete. The evidence job can succeed even on a red audit.

The collector lists only recognized artifacts from the same workflow run,
recovers previously collected receipts from prior attempt ZIPs, verifies
prior manifests, overlays new receipts, and keeps prior combined archives
inside `history/`. It inventories every file. After the new ZIP is uploaded,
it downloads the exact immutable artifact ID and checks its contents against
the local bundle and journal. Only then may it delete input artifact IDs
that have been safely included. Missing expected receipt directories, an
invalid ZIP, a failed upload or mismatched checksums prevent deletion. Unrelated
artifacts are untouched. A denied GitHub API permission can leave extra
artifacts; the uploaded verified archive remains available. The write
permission is restricted to the collection job. No personal token is needed.

A successful cleanup leaves just the latest combined development evidence
artifact among this audit's own artifacts. If retrying failed jobs, successful
receipts are recovered from the previous combined archive from the same run;
new receipts supersede old ones, and the original previous ZIP is retained
inside the latest bundle. Do not use prior runs or other commits as fresh proof
evidence. Download only the `zip-` artifact and send it for review.

This round changes the audit tooling, not algorithm correctness claims.
The 26 deferred acceptance specifications and 126 reference/numerical gates
remain open; there is no native L4 promotion.

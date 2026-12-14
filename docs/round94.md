# Round 94: incremental development verification

The development audit defaults to `incremental` on manual dispatch. The
optional `full` choice independently recompiles and replays every suite. The
existing workflow name, one `zip-AxiomInfer-development-evidence-*` download,
and same-run failed-job retries are unchanged.

## Reuse unit and conditions

Reuse is currently at the **whole Lean suite/import-closure level**, not at the
individual theorem or guard level. An unchanged successful suite skips Lean
installation, compilation, guards and axiom replay. A new suite, any change
within a suite's execution fingerprint, missing or incomplete evidence, or
unavailable provenance takes the existing full fresh suite path. The Python and
native regression suite and Gaussian provider audit always run in this round.
The separate exploratory proof-bank and integrated verification workflows are
unchanged.

The reuse driver searches up to 20 completed manual development audits on the
same branch and repository. It uses the newest available integrity-verified
combined archive, including a failed overall audit if its selected suite
passed. A failed or missing selected suite in that archive is replayed rather
than rescued from an older passing result. Old origin commits must be available
ancestors of the checkout. No artifact supplied by a pull request or fork is
eligible. Missing or expired artifacts and read failures safely fall back to
fresh work. Full audit is always available without historical artifacts.

The fingerprint includes the exact current per-suite plan, all transitive Lean
module hashes, generated guard/shard and axiom-query hashes, theorem inventory,
fixture generator and execution helper hashes, Lean and package locks, and the
reviewed execution portion of the workflow and driver. Historical input hashes
are independently checked against the Git objects for the original commit.
The aggregate registry and acceptance-link manifest are validated anew rather
than used to invalidate unrelated suites. Collector-only edits, the inline
suite list and the reviewed reuse/transport additions are normalized; changes
to the execution code or other execution settings cause conservative misses.
The normalization assumes the literal suite registration has no side effects;
keep independent suite generators and registration declarative. The hosted
runner image and remote artifact service are trusted infrastructure, not a
verified or bit-for-bit pinned execution environment.

A reused `report.json`, source files, logs and axiom inventory retain their
original bytes and original run/commit identity. `reuse.json` separately
records the current reuse identity, origin, fingerprint and immutable source
artifact ID/digest. The collector downloads each referenced prior archive once,
checks its digest and inventory, revalidates the original report with the
current strict checker, and checks every reused file against the source
archive. No project oleans are restored or executed. Reuse never grants an L4
promotion. Previous runs' archives are read-only; the current run's normal
verified upload/cleanup protocol still retires only its own intermediate
artifacts.

The consolidated summary distinguishes fresh and reused guards and theorem
checks, including original run and attempt. A full audit rejects cross-run
reuse. Use full mode for independent release and certification audits, or
whenever changing the verification trust policy. New suites and changed
closures are automatically replayed in incremental mode. Failed-job retries
within a run retain the same provenance rules.

```sh
gh workflow run development-audit.yml
gh workflow run development-audit.yml -f mode=full
```

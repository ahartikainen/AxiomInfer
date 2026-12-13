# Round 88 — one development evidence download

Round 87's hosted run 49107781661 passed all 2168 staged reference guards,
287 staged theorem axiom audits, 41 adaptive SMC guards, 33 spectral guards,
and 9 of 17 registered VI guards. Two four-case VI shards timed out after
2400 seconds each, without reporting an assertion failure. The original
registered guard inventory is unchanged; these eight cases remain unresolved.

## Run and download

Apply Round 88 after Round 87. The existing **AxiomInfer development audit**
workflow still has no required manual inputs. On a future audit, download only

`AxiomInfer-development-evidence-<run-id>-<attempt>`

from the workflow run's artifacts. It contains:

* `bundle.json` and `README.md`: overall result, job outcomes, source identity,
  receipt status, and a SHA-256/size inventory of the evidence files.
* `pre-rust-summary/` and `pre-rust-receipts/`: the existing verified summary,
  all original suite reports, exact derived test inputs, and logs.
* `provider-receipts/`: the Gaussian provider report, its dependency audit
  chain, axiom inventories, smoke tests, and retained historical receipt.
* `regression-receipts/`: the regression transcript and same-run receipt,
  including nonzero exits.

Intermediate artifacts remain separate so jobs can run independently and
successful receipts survive a **Re-run failed jobs** retry. The final collector
waits for all three job groups, including the provider. It runs even on job
failure, inventories available evidence, and marks missing or invalid receipts
incomplete. It uses the latest available provider/regression attempt in this
run, not an earlier success when a later receipt is invalid. The Gaussian
provider's current report is distinguished from its retained historical
convergence receipt. Top-level Gaussian logs, source and axiom inventory,
locks, and the dependency-report hash are checked; the raw nested chain is
preserved, not re-executed by the collector. No imported compiled objects are
executed. Workflow job outcomes must also indicate success.

This packaging change does not alter sampler code, existing proof evidence,
registered expectations, or any of the 126 open reference/numerical gates.
There is no need to rerun an already completed audit solely for packaging.
The eight unresolved VI guards require separate investigation; extending the
40-minute timeout alone is not claimed to fix them.

# Round 64 — repair the model-bound RMHMC audit

The supplied Round 63 Actions archive (commit
`a3b3fd3b344566383b2e7617db3e2fa823ed6d9d`, run `48744085748`, attempt 1)
reports an incomplete audit. Its SHA-256 is
`bc57e921426b76f681ecb6f330b480b8f617746db0fc0a373c01d2de7bc1fab7`.
The archived registry and both attempted module source/log hashes match
Round 63. The base HMC audit, RMHMC core build and Hessian module passed.
`AxIRMProvider.Metric` failed at `provider_metric_symmetric`: the source
expression is a `denseSoftAbsMetric` while the goal uses the provider's
`metric` projection. The repair explicitly unfolds that definition,
without altering the theorem statement or the mathematical contract.

After repairing that module, a serial local build exposed two errors in
`rm_phase_box_sound`: rational `1 / 2` was normalized to an inverse in the
executable expression, and the unqualified `energy` name was ambiguous
between HMC and RMHMC. The proof now normalizes the rational expression
with `one_div` and states the exact scalar Hamiltonian identity explicitly.
No executable algorithm or theorem statement is changed.

All 67 local dependency-closure modules compiled using Lean 4.36.0 and the
nine pinned dependency revisions from the offline Mathlib cache. Core
modules were built without warnings-as-errors, as in the Actions build;
all provider and integrated proof modules were built with warnings-as-errors.
The combined import and axiom audit passed for all 20 RMHMC provider
theorems, with only the allowed standard axioms. All ten executable smoke
checks passed. This is a local reference check using cached Mathlib,
not a fresh remote Actions receipt.

The joint RMHMC audit and executable smoke checks remain the verification
gates for the staged provider. The supplied failed audit is not promoted
to a successful receipt. Run **AxiomInfer RMHMC provider audit** on the updated
checkout. The previous HMC receipt and 277 accepted exploratory proofs
remain unchanged. No native L4 gate is closed by this repair.

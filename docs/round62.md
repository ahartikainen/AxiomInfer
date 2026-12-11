# Round 62: retained joint evidence and model-bound provider reference

The supplied Actions run 48717250181, attempt 1, at commit
`1b21daf6c2218e8397fabf7dcd2053bf764556dd` reported `joint_kernel_checked`:
277/277 module compilations, their umbrella import and all 277 axiom reports
passed. The archived registry is byte-identical to the local registry. All
module source/log digests, pinned dependency revisions, the exact audit source,
axiom log and accepted axiom sets have been replayed against the reconstructed
Round 61 checkout. The original archive is retained in
`verification/evidence/round61-integrated-audit.zip`, with a checked receipt in
`verification/integrated-audit-receipt.json`. This verifies consistency of the
supplied evidence; it is not a signed GitHub attestation.

## Provider boundary

`AxIProvider.Contracts` introduces a model-bound smooth exact provider. Its
primal must equal the actual model's log density as a function; the provider
must furnish real gradient and HVP correctness contracts. The existing
`GradientOracle` is constructed using the previously verified gradient
transport theorem. The HVP and directional error transport proofs are used
rather than reproduced. Exact HMC's existing trajectory proposal takes this
bound gradient and inherits the conditional involution theorem.

`AxIProvider.IntervalHMC` adds an executable partial rational-box interface:

- A successful box evaluation must enclose every point of the input box.
- The gradient is scaled by the rational half-step using the existing certified
  interval multiplication; the velocity callback supplies the **full scaled
  drift** (not an unscaled inverse-mass action).
- The kick, drift, leapfrog and repeated trajectory use the existing certified
  outward-rounded interval additions. Success encloses the ideal trajectory.
- `none` is propagated without replacing the state by a silently accepted or
  rejected proposal. A zero-step trajectory is a no-op, even when the provider
  would fail. Empty coordinate domains are permitted.
- These are soundness results, not totality/termination, precision sufficiency,
  native arithmetic or full Markov transition invariance claims.

The adapter explicitly does not instantiate AxiomAD's native API yet. A provider
must prove its own exact and whole-box contracts for the actual model, parameter
order, graph, data and backend. Pointwise gradient accuracy alone does not imply
a whole-box contract. RMHMC metric/third-derivative enclosures, model-specific
acceptance and native source/IR correspondence remain open. No L4 gate or
existing maturity classification is promoted by this patch.

## Audit

The historical proof context is intentionally unchanged. The opt-in provider
library is separate from the default Lake target until an explicit context
migration can revalidate the affected evidence. The new **AxiomInfer provider audit**
workflow has no manual inputs; it checks the retained archive, source registry,
only the necessary dependency-closed subset of integrated proofs, the new
provider modules, their theorem axiom reports and executable Lean smoke guards.
There is no need to rerun the 277-target proof batch.

```sh
python -m tools.retain_integrated_audit
python -m tools.audit_provider check
lake exe cache get
python -m tools.audit_provider audit --out verification/local/provider
```

Send the single `AxiomInfer-provider-audit-...zip` result after Actions finishes.

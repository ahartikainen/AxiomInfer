# Round 13 — Certify local implicit RMHMC roots and dense momentum transform

## Scope

Exact generalized leapfrog inverse and symplectic derivative, volume and phase MH invariance under the existing global reference contracts; executable local contraction and Picard root certificate, composition of actual implicit equations and interval refinement of that global reference on success.

## Limits

Local image and whole-box Jacobian enclosures must be valid; local roots need not exist for every state or step size. The link to the invariant global reference assumes its existing unique-root, differentiability, parity, measurability and joint density contracts. Reverse-domain membership needed for local branch consistency; no automatic branch selection or rounded-state stationarity.

No Rust code or native L4 claim. Use `python tools/audit_proofs.py` for full CI audit. The accompanying scoped validation evidence records freshly compiled modules, new theorem axiom dependencies and new guards; unchanged baseline source retains its previous evidence.

`RootPlan.Valid` requires whole-domain image and Jacobian enclosures. `certifiedLocalStep` checks both local contractions and executes bounded Picard steps; `none` is unresolved, not a rejected MCMC proposal. `denseMomentumBox` preserves the outer ambiguity versus inner genuine exhaustion distinction.

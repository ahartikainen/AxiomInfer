# Round 67: automatic matched RMHMC trajectories

The Round 65 remote root audit retained in Round 66 is the reference dependency.
This round adds a separate opt-in library, `AxiomInferRoundTripProvider`, without
modifying existing Lean sources, proof-bank manifests, or historical registries.

## Mathematics and executable contract

1. A successful automatic root search retains the semantic `RootPlan.Valid`
   predicate and the checked contraction condition. The uniqueness theorem is
   about **every** fixed point inside the original domain, not only roots that
   happen to belong to the narrowed output enclosure.
2. The model-bound adapter keeps the actual kick and drift certificates tied
   to the same exact input and intermediate momentum as its `LocalStep`.
3. `rmAutomaticRoundTrip` runs the existing automatic step at `eps` and again
   at `-eps` on the entire forward enclosure. The old half momentum and input
   position boxes must fit inside the reverse kick and drift uniqueness
   domains. The reverse kick identifies the intermediate momentum first; only
   then is the reverse drift certificate transported to the forward momentum.
   No comparison of approximate midpoints is used.
4. `rmAutomaticMatchedRun` collects both step records for each of a finite
   number of steps. On success the final enclosure contains an exact trajectory
   and the stored certificates imply an exact inverse trajectory at negative
   step size, in reverse order. A failure at any step propagates `none`.
   A zero-step trajectory returns the unchanged input and empty trace.

## Verification boundaries

These are reference-level, conditional theorems under the existing valid
model-bound evaluator and metric differentiability assumptions. They do not
prove success of a fresh numerical reverse solve from differently widened
boxes, existence of a globally measurable branch-selection policy, global
reversibility of that policy, preservation of volume, detailed balance, or
native L4. Numerical failure is not an ordinary Metropolis rejection. The
remaining transition proof must link the certified branch to a fixed exact
proposal policy and prove its guarded measure-preservation and acceptance
law before making any sampler-invariance claim. Native source/IR refinement
and an actual certified AxiomAD backend remain separate obligations.

## Audit

Run **AxiomInfer RMHMC round trip audit** (no manual inputs). The audit rechecks
the entire required provider dependency chain, checks the new module registry
and theorem names, compiles the four importable modules with warnings treated
as errors, prints the axioms of every new theorem, and executes the rational
smoke checks. One diagnostic ZIP is uploaded even if the audit fails. The
previous remote root audit receipt is retained and independently checked;
new reference evidence must come from the new audit. No native L4 gate is
promoted by the new registry.

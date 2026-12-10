# Round 49: Partial-energy guarded acceptance

`partialGuardedFinish` accepts an optional energy enclosure. An unresolved trajectory or either unavailable endpoint energy returns `none`. A certified mathematical exclusion returns the original phase without querying energy. For an admitted proposal, the successful rational decision encloses the same exact accepted or rejected phase. If the admitted probe stabilizes, both partial energy calls eventually succeed with tightening bounds, and the log-uniform comparison is strict, the finishing computation eventually succeeds.

## Scope

This strengthens the existing guarded precision transition scope at its acceptance boundary. The theorem assumes a sound partial energy oracle and already-certified proposal enclosure. It does not construct the coupled model's guarded branch, certify the full numerical trajectory, identify the capped source-to-position law, or prove unconditional progress. No new L3 component is added; the broad SoftAbs RMHMC family remains L0. No native changes.

## Validation

Lean 4.36.0, pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Four new theorem declarations compiled and passed the axiom audit; ten focused executable Lean guards passed. All 110 existing Python regression tests passed. All 188 previous module source hashes and three dependency locks match the Round 48 report. The reconstructed baseline tree matches Round 48. Prior audits and guards are retained, not freshly replayed. Full clean Lake rebuild was not completed; the larger dense dependency graph was stopped under the available memory/time constraints. Three model-specific integration drafts are excluded from this verified patch and separately archived without a verification claim.

# Round 74: RMHMC exclusion and conditional completion

Round 73's uploaded position-law audit checked all 30 theorems, five
modules (including the aggregate import), and both executable smoke
suites. The exact archive and source-bound receipt are retained. Earlier
proof registries and accepted proof-bank records remain unchanged.

## Certified fallback

The existing automatic matched trajectory is the primary proposal
certificate. When it cannot resolve, `rmCompletionProbe` uses the existing
`guardExclusion` theorem and fixed-branch solver with the initialized
policy's kick/drift domains and contraction bounds. Only precision and
iteration budgets vary. A certified later forward exit, reverse exit,
or strictly non-returning round trip allows a mathematical hold. Failure
of the solver or failure to prove exclusion is still outer `none`.
The fallback is not evaluated after primary success.

`rmCompletionTransition`, `providerCompletionBox`, and
`providerCompletionSearch` are the new opt-in execution path. Their
successful results refine the same `guardedReference` and
`providerCappedPosition` as before, not a modified reference kernel.
The original Gaussian tape and log acceptance draw remain fixed.
The inner `none` produced by certified capped Gaussian exhaustion can
return the original position; outer `none` cannot.

## Progress

For a fixed Gaussian tape, `PartialFinishProgress` requires either
eventual certified exclusion or a certified candidate plus eventual
successful partial energy evaluations whose lower and upper endpoints
converge to the two exact energies. The existing no-tie lemma for the
continuous uniform law then supplies conditional almost-sure completion
of acceptance; no assumption of uniform bounded precision is made.
`completion_position_finite_ae` composes that with eventual refresh
success/exhaustion. `position_precision_search_append_stable` proves that
extending a finite attempt list cannot change an earlier successful
result. The provider specialization changes only the log enclosure as a
function of the acceptance draw. The same-tape soundness theorem separately
requires valid model/config/tape enclosures at all attempted precisions.

This does **not** prove convergence of the actual spectral guesses, interval
oracles, Gaussian arithmetic, implicit root solver or all branch
certificates. In particular, sound intervals need not tighten, equality
on a guard boundary may remain unresolved, and the fixed-branch fallback
may fail to produce a certificate. The per-tape almost-sure statement is
not a joint-source theorem without a suitable measurable success event
and almost-everywhere progress of the refresh and proposal stages. An
output box encloses an exact reference sample; its midpoint is not a
certified exact-law sample. No new native L4 scope is certified.

## Verification

Run **AxiomInfer RMHMC completion audit** (no manual inputs). The workflow
revalidates the retained Round 73 evidence and builds the actual position
provider dependency chain; then it compiles and audits the new modules
with warnings treated as errors, checks the theorem inventory, and executes
both smoke suites. The single uploaded ZIP is diagnostic even on failure.

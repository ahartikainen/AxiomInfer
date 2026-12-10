# Round 40: executable adaptive SMC L3

Baseline: Round 39, commit `9824d24a73e2ad6c2ff241d77a4a7477b048dbb9`, tree `3df986c9e64cffd551a6409d86fe722503e2d474`.

## Checked additions

- `SMC.AdaptiveDecision` (6 theorem declarations).
- `SMC.AdaptiveTape` (7 theorem declarations).
- `SMC.AdaptiveNumericalRun` (10 theorem declarations).
- `SMC.AdaptiveProgress` (10 theorem declarations).
- `SMC.AdaptiveRawTape` (6 theorem declarations).

The executable strict interval comparison returns `some true` only if
upper(a) < lower(b), `some false` only if upper(b) <= lower(a), and
`none` if neither can be certified. The ESS comparator applies this to
(sum w)^2 and threshold * sum(w_i^2), using outward-rounded vector sums
and rational interval products. For positive squared-weight total this
is equivalent to the usual ESS ratio. For nonnegative positive-total
weights it eventually resolves away from a threshold tie when the input
interval endpoints converge. Zero total is handled by the selected
stage; an exact tie is false, but convergence of endpoints alone need
not certify equality.

The adaptive source is attached to the incoming population before its
selected stage; choice is a measurable set of incoming scaled states,
independent of the current tape. Each executed alternative or reference
uses its lane-indexed source; a genuine skip is the identity. The
sequential product-pushforward law is exactly `adaptiveRun` from Round 39.
A finite `Fin T` product of all stage tapes is also allocated up front.
The checked product splitting, association and map composition proof
identifies its deterministic replay with the sequential law, and every
ancestor uniform is in [0,1) almost surely. Skips do not consume/reuse
later lane addresses; the fixed stage index retains the tape assignment.

The `AdaptiveBoxRefines` contract links both numerical stage alternatives
and the branch decision to the same fixed ideal policy, population and
original tape. A successful numerical transition refines the actual
chosen stage and a genuine skip changes neither population nor evidence.
The full run and its `findSome?` precision search refine the same ideal
adaptive replay. Extinction has zero absorbing evidence; arithmetic or
branch exhaustion returns unresolved, not an estimator. A finite
resolution trace yields a common successful precision prefix. The
concrete ESS-monitor policy is measurable and its numerical decisions
refine exactly that ideal choice set. A unit-potential identity-mutation
resampling stage can be skipped with arbitrary measurable ESS-monitor
selection while preserving every measurable continuation test.

## Scoped L3 and remaining limits

Nonempty particle population, fixed finite list of predictable stage policies and supplied jointly measurable mutation realizations (including extinction fallback) of the stated kernels. All initial/monitor/weight/uniform/mutation boxes must enclose the same exact state and indexed tape at each attempted precision, and certified decisions must match the measurable ideal policy before consuming offspring draws. A strict ESS cross-product decision eventually resolves with tightening monitor intervals away from ties; equality can require an exact certificate. Positive-weight stages require strict resampling cells and eventual mutation success; exact extinction requires a zero certificate. A finite eventual-resolution trace is required for complete-run termination. The evidence interval encloses the ideal estimator, not a proof of unbiasedness conditional on numerical success. Compatible alternatives must preserve reference continuation tests on every selected population. For normalized consistency require positive finite true evidence, compatibility for both numerator and evidence, common fixed finite reference horizon, and common bounded potentials M >= 1. ESS decision soundness does not prove arbitrary ESS/temperature policies are target-preserving. General adaptive annealing, bootstrap-specific contracts, growing-horizon and unbounded convergence, unconditional numerical resolution, native source/PRNG correspondence, and general model-to-oracle construction remain open.

## Validation

All 5 new modules compiled with Lean 4.36.0 and pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 39 new theorems passed the scoped axiom
audit; all 159 previous module hashes and dependency locks are unchanged.
All 20 new executable guards passed using targeted imports, including
strict/tied/ambiguous ESS comparisons, alternate mutation, skip, state-dependent
branching, certified extinction, mutation failure and precision retries.
All 100 Python tests passed. Prior audit records are retained, not freshly
replayed. Full clean Lake rebuild remains outstanding; style/deprecation
warnings remain.

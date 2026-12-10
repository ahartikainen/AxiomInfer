# Round 42: independent-pilot grid annealing L3

Baseline: Round 41, commit `abe054dbf99bc9dc46aa28df7b56078a6e297de1`, tree `3e4742c9b6a2a0ee8db833ec488f9875af6dd664`.

## Checked additions

- `SMC.AnnealingDecision` (9 theorem declarations).
- `SMC.AnnealingTarget` (10 theorem declarations).
- `SMC.AnnealingTape` (10 theorem declarations).
- `SMC.AnnealingConvergence` (9 theorem declarations).

The pilot is a separate diagnostic population, not the production particles.
Given a fixed finite grid and one-increment base density q, the selector tests
integer jumps from largest to smallest using the division-free ESS comparison.
The first admissible jump is frozen; the last increment is shortened to land
exactly at the target. A comparison that is unresolved cannot be skipped;
a genuinely inadmissible pilot is reported separately. An empty or zero-mass
pilot does not qualify as a successful plan. The exact pilot comparator is
linked to the rational interval implementation. No monotone-ESS assumption
is needed for the finite search, and the proof does not claim that later
production ESS is controlled by the diagnostic pilot.

For prior mu, the independently specified target is mu.withDensity(q^k).
Reweighting by q^d and then mutating using a kernel preserving the target at
k+d gives exactly the target at k+d. Every partition with total K therefore
estimates the same unnormalized terminal measure. The independent pilot law
mixes fresh fixed-schedule production laws, and the expectation is the same
for each schedule. A separate theorem ties a successful executable pilot
plan to that expectation. The exact-rational counterexample demonstrates that
reusing a production particle to choose the schedule can bias evidence from
2 to 7/3 despite each fixed schedule having invariant mutations and correct
expectation.

The production source law is the independent product stage/lane tape from
Round 40, using the frozen schedule and mutation at the new temperature.
Production weights are computed as powers of supplied base-density boxes,
not separate unchecked stage weights. Precision retries retain the original
pilot cloud, selected mathematical schedule and production tape. Genuine
zero evidence remains distinct from exhausted arithmetic. A conditional
finite-budget production theorem follows from the eventual-resolution trace.

With M >= 1 bounding q, every positive-jump schedule has at most K stages
and every potential is bounded by M^K. The finite-horizon second-moment
bound from Round 38 thus yields a conservative uniform Chebyshev bound,
independent of the pilot distribution. Integrating the conditional production
bounds proves concentration for the mixture and normalized consistency even
for pilot distributions changing with production particle count. Extinction
is explicitly included in the normalized error event.

## Scoped L3 and remaining limits

The pilot must be independent of the fresh production population and mutation tape. A fixed finite grid K > 0 and finite nonnegative base q are supplied; equality q^K = L must hold to target a specified likelihood L. The ESS selection certifies the chosen increment on the pilot cloud, not a guaranteed ESS threshold at later production stages or the final remainder. Positive pilot mass is certified; exact ties may require exact certificates, and a certified lack of an admissible jump returns no plan. Strict comparisons eventually resolve under tightening enclosures; production termination requires an eventual-resolution trace and sound mutation/weight/tape oracles. Mutation kernels must preserve the corresponding unnormalized tempered measures and have supplied jointly measurable source realizations. A successful numerical result encloses the same ideal estimator, not a guarantee of unbiasedness conditional on numerical success. No arbitrary live-particle adaptive temperature policy, growing grid, universal model-to-oracle construction, unconditional numerical resolution, native PRNG or hardware correspondence is claimed. The uniform concentration bound requires a common finite base bound M >= 1, bounded nonnegative tests, fixed K, positive pilot jump sizes almost surely, and positive finite true evidence for normalized consistency. The bound is conservative and does not imply finite-sample normalized unbiasedness.

## Validation

All 4 new modules compiled with Lean 4.36.0 and pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 38 new theorems passed the scoped axiom audit.
All 167 previous Lean module source hashes and dependency locks are unchanged.
All 22 new executable guards passed using targeted imports, and all 110
Python regression tests passed (5 new independent exact-rational checks).
Previous audits are retained rather than freshly replayed. A full clean
Lake rebuild remains outstanding; style/deprecation warnings may remain.

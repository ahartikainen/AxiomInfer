# Round 41: bootstrap filtering L3

Baseline: Round 40, commit `0ba8094e8d85e6b5cbced46822ac6e7776f93aed`, tree `61edab93991bc4bd59c986dbf7c49551b6081f3a`.

## Checked additions

- `SMC.BootstrapFilter` (11 theorem declarations).
- `SMC.BootstrapConvergence` (9 theorem declarations).
- `SMC.BootstrapTape` (8 theorem declarations).

The initial population is sampled from the predictive law for the first
observation. Each nonterminal observation multiplies the measure by its
likelihood, resamples, and predicts with the transition to the next time.
The terminal observation instead uses the identity mutation. This makes
the final population a resampled approximation to the same-time posterior,
not the next predictive law. There is at least one observation by
construction, including when the list of nonterminal links is empty.
The independent forward filter is built using `withDensity` and `Measure.bind`.
Its integral for every measurable nonnegative test equals the backward
Feynman-Kac integral for the exact bootstrap stage schedule. Consequently
the actual scaled particle estimates, including their evidence, are unbiased
for the forward unnormalized targets. Their expectations do not depend on
the extinction fallback. With positive finite previous evidence, prediction
from the previous normalized posterior is a probability measure and the
next marginal likelihood is the previous evidence multiplied by the
conditional likelihood of the new observation. Bounded likelihoods give
finite true evidence and the Round 38 Chebyshev bound; Round 39 ratio
convergence identifies the normalized terminal target as the forward
posterior, with extinction included in the error event.

The supplied measurable transition and fallback realizations are compiled
into the same stage schedule. Round 40's finite product tape is reused
with an always-reference decision, proved equal to the fixed bootstrap
kernel schedule. The terminal numerical input copies the selected
ancestor box, eliminating the need for a terminal propagation oracle.
The full precision runner refines the original product-tape replay;
certified extinction and unresolved computations remain separate.
Conditional finite-budget resolution requires sound boxes and an
eventual-resolution trace. No new randomness is drawn during retries.

## Scoped L3 and remaining limits

Nonempty particle population; initial predictive prior is a probability measure; at least one fixed observation, with finite nonnegative measurable likelihood potentials and Markov transitions on a common measurable state space. Final observation is weighted and resampled without propagation. True previous evidence must be positive finite for normalized prediction and likelihood increments; bounded potentials are required for finite-horizon concentration, bounded nonnegative measurable tests and positive finite final evidence for normalized consistency. Transition and extinction fallback realizations must be supplied with their measurable uniform-source laws; numerical oracles enclose the same exact indexed tape and state at every precision. The terminal resampling mutation is executable ancestor copying. Conditional finite-budget resolution requires an eventual-resolution trace; extinction requires zero certification. Unresolved arithmetic is not a filter estimate. No finite-sample unbiasedness of normalized ratios, convergence uniform in time, arbitrary adaptive resampling of weighted populations, general adaptive annealing, unconditional numerical resolution, native PRNG correspondence or universal model-to-oracle construction is claimed.

## Validation

All 3 new modules compiled with Lean 4.36.0 and pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 28 new theorems passed the scoped axiom audit.
All 164 previous Lean module source hashes and dependency locks are unchanged.
All 12 new executable guards passed using targeted imports, and all 105
Python regression tests passed (5 new independent exact-rational checks).
Previous audits are retained rather than freshly replayed. A full clean
Lake rebuild remains outstanding; style/deprecation warnings remain.

# Round 11 — joint Gaussian generation and capped HMC

## Probability contracts

The scalar accepted-event law from Round 10 is extended to an independent
finite product of trial pairs (Laplace proposal and open uniform acceptance).
`firstGaussian` selects the first genuinely accepted proposal, and its
success-restricted measure equals the retry-success mass times a normalized
standard Gaussian. Write `s = sqrt(2*pi)*exp(-1/2)/2` for the one-trial
success mass and `r = 1 - (1-s)^n` for a fixed budget of `n` trials per
coordinate. For dimension `d`, the product of success-restricted coordinate
laws has mass `r^d`. Scaling each coordinate by its standard deviation
recovers the exact diagonal momentum law. The empty vector succeeds even
with zero retry budget; a nonempty vector with zero budget genuinely exhausts.
These are ideal independent-source results, not PRNG guarantees.

## Stochastic transition and numerical refinement

The independent uniform MH acceptance draw realizes the existing exact
phase-space kernel. Marginalizing the independent momentum gives the existing
HMC position kernel. The capped refresh has a position-independent success
mass; on true exhaustion it returns the unchanged position. Its ideal law
is therefore `r^d K + (1-r^d) I`, which preserves the normalized target.
The signed-uniform trial algorithm is connected pointwise to the ideal
Laplace/uniform pair stream. The latter is the probability source specified
by the exact law, not an implemented random-bit generator.

The executable interval update returns `none` on unresolved arithmetic, not
on genuine trial exhaustion; the inner optional momentum represents genuine
exhaustion. The collector does not substitute a missing variate or continue
with fresh random inputs after ambiguity. The returned position enclosure on
numerical success contains the ideal capped-transition position with those
same draws. This uses valid input enclosures, original uniforms in (0,1],
fixed state-independent budgets, and valid kick, drift and energy oracles.
A successful numerical result is not claimed to have the exact distribution
conditional on success, and no rounded-state stationarity or almost-sure
refinement termination theorem is implied.

## Limits and next steps

The reviewed scope is static, fixed-length, diagonal-mass HMC. Dense-mass
refresh, adaptation, ergodicity and mixing guarantees, actual AxiomAD model
oracle discharge, random-bit realization, native arithmetic and parallel
backend refinement remain distinct obligations. No Rust code or native L4
claim is introduced. The joint Gaussian source can also be reused for
variational inference and the conditional RMHMC momentum law.

Use the locked Lean toolchain and `python tools/audit_proofs.py` for a full
repository audit. The Round 11 local validation report records the actual
checked modules, source hashes and test commands; unchanged prior theorems
retain their Round 10 evidence rather than implying a new full Lake build.

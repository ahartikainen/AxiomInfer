# Round 32: Continuous SMC and same-draw RMHMC acceptance

Lean-only reference development. Historical base: `eb5acaabeebe61a852fe3ac236bd954ca164cc0e` (Round 31 tree `7ed05422fd44bcf3a361078c95d05ab7032bc632`).

## Continuous SMC

- `ContinuousRun` constructs the measurable population Markov kernel by
  normalizing finite nonnegative potentials and applying a probability mutation
  kernel. The independent offspring product is a measurable probability law.
  On positive total mass, categorical ancestor selection followed by mutation
  has exactly the normalized offspring law. Extinction uses a specified fallback
  and zero evidence; later stages cannot resurrect the evidence.
- The scaled kernel attaches the updated evidence to the new population.
  Iterating the actual kernels along any fixed finite stage schedule proves
  the Feynman-Kac expectation of the unnormalized empirical test. The test
  function may be nonnegative and measurable (extended-valued integrals).
  For the constant-one test this is evidence unbiasedness, in the nonnegative
  extended-real sense; a finite expectation requires finite target evidence.
  The theorem requires a positive particle count and iid initialization. It
  does not assert unbiasedness of the normalized empirical test by itself.
- For a nonempty standard Borel state space, a jointly measurable uniform
  mutation realization exists and independent per-lane uniforms realize the
  product law. This is a noncomputable existence theorem, not an algorithm for
  constructing arbitrary mutation samplers or a guarantee about a PRNG.
- `ContinuousNumericalRun` adds an executable rational interval driver over a
  finite list of stages. Each numerical success refines the exact same-tape
  run and the accumulated evidence. `some none` means certified extinction;
  outer `none` is unresolved and must not be used as an estimator value.
  The numerical driver requires valid state-dependent weight and mutation
  enclosure oracles; it has not been proved to terminate successfully almost
  surely or to realize the exact probability law on all inputs. Joint source
  realization for the concrete tape driver is a separate open obligation.

## RMHMC acceptance

- `AcceptanceResolution` adds a rational-interval log acceptance comparison.
  The lower/upper thresholds bound min(0, H_old - H_new); decisions are sound
  for the supplied log uniform and energy enclosures. Overlap is unresolved.
- A finite list of precision attempts on the same draw and exact energies
  returns a certified decision or `none`; it never converts exhaustion to a
  rejection. Tightening endpoint sequences eventually resolve strict decisions.
  For fixed exact energies, the tie has zero mass under the continuous
  uniform law on (0,1], so under the stated convergence hypothesis a finite
  precision prefix exists almost surely. No universal finite budget follows.
- This comparison/search is not yet integrated with the complete guarded
  trajectory driver. Model-derived enclosure coverage, reverse-domain and
  branch boundary classification, joint source resolution, rounded-point
  invariance and global mixing are still separate obligations.

## Verification

Three new modules and 36 new theorem declarations (27 SMC, 9 RMHMC) have been
compiled and checked for allowed axiom dependencies in pinned Lean 4.36.0.
Thirteen added executable Lean guards and the existing 92 Python regression
checks pass. Prior 135 module source hashes, dependency locks and Round 31
source tree match; the previous 1016 theorem audit records are retained, not
rerun. A full Lake rebuild and full precision smoke file were not completed;
new guards were checked via the accompanying scoped script. Style/deprecation
warnings are recorded in compilation logs. All 52 existing verification
scopes keep their levels (48 L3, 4 L0). No broad family promotion or native L4
claim is made. Rust implementation is unchanged.

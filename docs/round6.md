# Round 6: Lean-only numerical algorithm contracts

The following scopes extend Round 5. Their proof dependencies and limitations
are listed in `verification/levels.json`. A scoped L3 claim is not an L3 claim
for the enclosing inference family. No Rust is introduced in this round.

| Scope | New guarantee | Remaining boundary |
| --- | --- | --- |
| Square root and logarithm | Executable rational enclosure; square-root bracket width is exactly halved on each step | Log comparisons may be inconclusive; finite fuel is not a guarantee of attaining a requested tolerance |
| Global finite rounding | Minimum absolute error over the finite binary-format value set, for binary32/64/128 parameters | Exhaustive, slow reference search; canonical global IEEE tie behavior, signed zero, NaN, infinity, operation-level and hardware semantics not certified |
| Diagonal quadratic HMC | Discharged energy/kick/drift contracts; complete fixed-length phase update at supplied momentum and uniform, with certified point error on success | No continuous random-variate generation, dense mass, long-run rounded-chain law or arbitrary model contract |
| NUTS tree | Ordered trajectory enumeration and interval refinement, sound continuation under node contracts | Not the dynamic root expansion/stopping/selection law |
| Generalized leapfrog | Exact time inverse and momentum-flip involution | Requires unique exact implicit roots and parity; no volume or metric differentiation guarantee |
| Vector implicit root | Existence and uniqueness for global contractions; executable residual enclosure | Model-specific contraction/domain and certified root evaluation needed |
| L-BFGS | Bounded numerical iteration, certified strict objective decrease or stationarity tolerance, bounded curvature history | Oracle contracts and convergence assumptions; no trust-region Newton-CG yet |
| Particle step | Exact two-rank offspring law, pure finite-state batch update, one-stage weighted Feynman-Kac identity | Positive total weights and ideal rank law; multistage and continuous/annealed process remain open |
| VI | Fixed-noise pathwise derivatives, executable mean-field gradient and strict-lower full-rank derivative enclosures | No expectation-level gradient, Gaussian noise generator or complete stochastic/full-rank iteration |

## Numeric policy

Successful enclosure computations are sound over exact rational arithmetic.
Where a rational midpoint is returned, the stated tolerance bounds its error
relative to the exact reference with the same inputs. Failure and uncertainty
are not accepted as rejection or convergence. A finite-state distribution
cannot generally equal the ideal continuous target in total variation; a
single-step coupling or weak-error certificate is not a stationarity proof.

The global finite rounding reference checks all permissible quantum exponents;
it refuses input magnitudes outside the maximum finite magnitude. It does not
promise IEEE overflow behavior, canonical tie behavior across different
lattices, or efficient computation. In particular it should not be used as a
production FP128 rounding routine. Its purpose is an executable reference
against which faster algorithms may later be refined.

## Reproduction

Run `python tools/audit_proofs.py` and `python -m unittest discover -s tests -v`
with the pinned Lean and Mathlib toolchain. The audit checks the build,
registered theorem dependencies, executable guards, and source fingerprints.
The Python checks are independent formula/regression tests, not proofs of the
Lean implementation. The review ledger is only valid for a successful audit
of the matching source hashes.

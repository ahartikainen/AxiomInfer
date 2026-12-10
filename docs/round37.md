# Round 37: independent raw-source Gaussian ADVI and precision refinement

This increment is built on Round 36. It retains all previous reviewed scopes and adds one integrated L3 scope for a fixed finite capped Gaussian mean-field or full-rank ADVI step. The broad VI family remains L0; stochastic-process convergence and general numerical totality are not silently assumed.

## Independent raw source and exact batch law

`Variational.RawSource` specifies a fair sign independent of two uniforms on `(0,1]`, with product measures over trials, coordinates, and batch observations. The signed proposal and acceptance uniform push forward to exactly the existing trial law. All uniforms are valid almost surely. This is a mathematical independent source law, not a proof of a native PRNG or hardware implementation.

`Variational.RawBatch` relates the actual list-driven ideal Gaussian batch to the first-success product reference. With `n` observations, `d` coordinates and `t` trials per coordinate, genuine batch success has mass `(retrySuccess t ^ d)^n`. The success-restricted pushforward is that mass times the product of standard normal measures. Exhaustion is not a Gaussian sample and is never replaced with a constant noise draw. For integrable gains, holding the variational state on genuine exhaustion multiplies the expected ideal gain by the success mass. This is not a guarantee of an unbiased estimator conditional on a successful numerical evaluation.

## Executable refinement

`Variational.SourcePrecision` keeps the cap, logical source indices, batch and input state fixed across precision attempts. Only grid bits, Taylor terms, range-reduction parts and square-root/log bracketing fuel may vary. Each attempted rational box must contain its corresponding original real draw, including its sign. The gradient oracle must enclose the model gradient over the input box at every attempted precision. The returned `Option (ADVIPrecision × Option S)` distinguishes:

- outer `none`: all attempted precisions unresolved;
- `some (precision, none)`: certified genuine Gaussian batch exhaustion;
- `some (precision, some state)`: certified update using the original batch.

For either parameterization, a successfully returned parameter coordinate is within `abs eta * tol` of the exact stochastic update evaluated at the same rational input state and exact random batch. The full-rank result also covers every strict-lower matrix entry (the unused entries have zero ideal update). These results use the actual previous `generatedMeanField` and `generatedFullRank` algorithms, not replacement update rules. If a scheduled precision attempt succeeds then a finite prefix search returns a certified result, including genuine exhaustion. This does not prove that the supplied oracles will eventually certify a result on every or almost every tape.

The broad VI gaps remain general model-derived enclosures, almost-sure numerical resolution, unconditional stochastic-process convergence, approximation quality, and native finite-hardware/PRNG correspondence. No Rust or L4 changes are introduced.

## Validation

All three new modules compile with Lean 4.36.0 against Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 25 new theorem declarations have been audited with no axioms outside the repository allowlist. All 13 new executable guards and all 92 existing Python regression tests passed. The previous source and dependency locks are unchanged. This is a targeted incremental validation, not a fresh full Lake build or full repository audit; earlier evidence is retained, not newly verified. See the accompanying validation archive for the executable guard results and source-bound records.

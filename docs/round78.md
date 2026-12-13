# Round 78: convergent Gaussian tape evaluation

Round 77's completed convergence audit is retained without modifying the
historical source registry. The original archive is checked recursively,
including exact report, module, smoke-test and axiom-log hashes. It is not
a native L4 certificate.

The new reference extension uses the already certified direct rational
logarithm series for both uniforms in each rejection trial. The trial
threshold is the same as `gaussianTrial`: `-(((-log u)-1)^2/2)`.
The output sign and the original order of the finite tape are preserved.
The new executable path distinguishes:

- outer `none`: unavailable log or unresolved comparison;
- `some none`: the fixed finite tape actually exhausted;
- `some (some enclosure)`: the first accepted variate is enclosed.

The scalar and vector progress theorem targets require tightening input
endpoints, positive exact uniforms, the fixed signs, and no exact ties.
They do not require monotone nested intervals. The finite tape is fixed:
changing precision cannot replace a draw or skip an unresolved trial.
A zero-dimensional vector succeeds. A positive-dimensional vector requires
all coordinates to certify before it can return a vector or exhaustion.
The exact standard-normal vector is the existing `generatedMomentum` at
unit variance; no new random law is introduced.

`providerSeriesMomentumRefreshBox` applies the existing certified SoftAbs
square-root metric to the standard-normal vector. The new
`providerSeriesCompletionBox` also uses the direct series for the original
Metropolis uniform, and refines the existing guarded capped position law
when it succeeds. These are separate reference entry points; the prior
verified provider API and proof context remain unchanged.

The new registry stages the extension for a strict joint Lean/axiom audit.
The single permanent `AxiomInfer development audit` workflow checks it
and the dependency chain. It still uploads one diagnostic artifact even
on failure. No new workflow or manual dispatch input is introduced.

Remaining gaps: construction of measurable tightening raw-uniform
intervals, almost-sure tie exclusion for the entire raw source, convergence
of the spectral factor and implicit-root oracles, full joint-source
completion for the new path, native AxiomAD binding and native refinement.
No L4 promotion is made. The direct exact-rational series is a correctness
reference; it may be slow near zero and is not a native performance claim.

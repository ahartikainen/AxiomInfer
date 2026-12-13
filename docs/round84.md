# Round 84 — exact two-dimensional VI fits and addressed batch execution

This round adds a self-contained positive-Cholesky reference for the frozen
`gaussian_correlated_2d` and `coupled_quartic_2d` targets. The reference does
not replace the existing `meanFieldStep`/`fullRankStep` log-diagonal ADVI
implementation. It supplies executable acceptance evidence for the two
`complete-vi` deferred cases, which remain open for reviewed integration and
full convergence/numerical/source-law coverage.

## Executable reference and mathematical contract

`AxiomInferVIReference.Runner` uses five exact rational parameters:
location `(x,y)` and the lower-triangular factor `[[a,0],[b,c]]` with
`a,c > 0`. Mean field additionally requires `b=0`. The covariance is
`(a^2, a*b, b^2+c^2)` in `(C11,C12,C22)` order. The analytic layer proves
positive leading principal minor and determinant. The target density is
unnormalized; no unspecified constants are included in objective comparisons.

* `pathwise`, `batchGrad`, `batchEnergy`, `logDiagonalGradient` expose the
  polynomial target evaluation, complete finite-batch pathwise derivatives
  and the coordinate conversion to log-diagonal gradients. The entropy
  contribution for a positive scale `a` is `1/a`, and for its log coordinate
  is exactly `1`. Mean-field lower-factor gradients are masked. The real
  directional-derivative proof uses the actual definitions, and the cast
  theorems identify the rational pathwise/batch computation with those real
  derivatives. The coordinate conversion is not an equivalence of finite
  direct-scale and log-scale gradient steps.
* `step` admits only positive scale states, a matching logical address,
  positive step size, nonnegative tolerance and a nonempty supplied batch.
  A deterministic dyadic proposal rounds down each exact rational gradient;
  Euclidean division proves the signed rounding error is in `[0,2^-p)`.
  The first precision in the supplied schedule with `p <= 256` and a checked
  coordinatewise tolerance is selected. If such a precision has `2^-p <= tol`,
  the search is guaranteed to return a certificate. No noise draw is regenerated
  on retry. The per-step actual update error is bounded by `eta*tol` against
  the exact batch update at the **current** state. This is not a bound against
  a separately evolved exact trajectory.
* `run` advances an address only after a successful step. It distinguishes
  invalid input, unresolved arithmetic and an update outside the positive
  factor domain. It returns no partial state on failure, and it never clips
  or silently redraws. An empty run validates its initial state. Typed
  split/resume and failed-prefix identities are proved for arbitrary lists
  of jobs. The model/family and tape are caller inputs; there is no serialized
  or cryptographically bound checkpoint, no RNG implementation, and no
  persistence of partial native state. The precision search is finite; the
  low-level algebraic definitions are total Lean functions and must not be
  used as substitutes for the checked runner.

## Analytic correlated-Gaussian fit

The four sign vectors have zero means and identity second moments. For the
quadratic Gaussian target, Lean proves their batch objective and gradient
agree exactly with the corresponding analytic moment formula. This is
quadrature, not four independent Gaussian draws. For general nonlinear
models the finite-batch objective is only the objective for that given tape.

For the frozen target precision `[[2,1],[1,3]]`, the optimum location is
`(1,-2)`. The real optimum covariance for mean field is `diag(1/2,1/3)`;
for full rank it is `[[3/5,-1/5],[-1/5,2/5]]`. Lean proves these optima
maximize the moment-form ELBO using completion of squares and
`log r <= r-1`. Quantitative objective-gap lower bounds control the factor
and location errors. Entropy is expressed as `log(a)+log(c)`, equivalently
`log(det(C))/2`, up to the fixed Gaussian entropy constant. A computable
rational upper bound on the Gaussian objective gap uses the optimum
covariance determinant and the actual positive factor; Lean proves this
bound without approximating a logarithm. Its real interpretation is also
proved for rational runner outputs.

The fixture oracle uses a matrix-vector affine map and the frozen Gaussian
precision, not the Lean gradient formulas. For both targets it evaluates
polynomial directional derivatives using exact Richardson extrapolation of
symmetric finite differences; the degree is at most four, so cancellation
is exact. Entropy derivatives are added separately. The fixtures cover
1-, 4- and 8-draw batches, zero-batch rejection, both parameterizations of
the gradient, signed rounding, precision exhaustion, invalid states/addresses,
nonpositive factors after a step, nonlinear repeated runs and split/resume.
The six 128-step Gaussian fits (three initial conditions per family) compare
exact rational fitted states against this independent oracle. The oracle
checks location/covariance errors below `1e-5`; the exact states and rational
objective-gap certificates below `1e-8` are also replayed in Lean.

The stricter actual observed maximum errors, over these six fits only, are
approximately 5.22e-8 (location), 2.38e-8 (covariance), and 2.74e-15
(certified objective-gap upper bound). These are not general convergence or
floating-point guarantees. The new strict compile and axiom inventory check
all named theorems; no native L4 claim is made.

## Correction to the registered original VI fixture

The original Round 81 `VIRun.lean` full-rank snapshot expression
`xs[i.val]![j.val]!` is rejected by Lean 4.36 (the lexer sees `![`). The
fix parenthesizes the first lookup: `(xs[i.val]!)[j.val]!`. The generator
is the source of truth. Regenerate the fixture and refresh the pre-Rust
registry together. The original fixture IDs, expected values, all 139 core
source dependency hashes, other fixture group hashes, source-context hash,
level declarations, 126 open reference/numerical gates and 26 deferred
acceptance vectors are unchanged. The changed registry and generator hashes
must be recorded by any future audit. A build or syntax fix alone does not
count the 17 original `VIRun` guards as passing.

## Reproduction

```sh
python -m tools.vi_reference_cases check
python -m unittest discover -s tests -p test_vi_reference.py -v
python -m tools.audit_vi_reference --out build/round84-vi-audit
python -m tools.audit_pre_rust check
```

Use `--direct` for the pinned offline Lean/Mathlib cache, with the restored
environment's `PATH`, `LEAN_PATH` and `MATHLIB_ROOT`. The extension audit
checks Lean and Mathlib plus all eight pinned Mathlib package revisions;
it rebuilds both new modules, executes every generated guard and audits all
theorem axiom dependencies. It does not rebuild Mathlib. For the original
registered VI fixture use `tools.replay_pre_rust_groups --group VIRun` with
sufficient per-module/guard budgets. A passing scoped extension is not a
substitute for that original registered replay.

Remaining VI work includes integrating the positive-Cholesky reference or
an equivalent certified log-diagonal runner into the ordinary library,
continuous Gaussian-source proofs, multi-step numerical/stationarity
certificates, general dimensions/models, persisted source-bound replay and
native correspondence. No GitHub Actions workflow is added or required by
this extension.

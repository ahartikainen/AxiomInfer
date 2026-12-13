# Round 82 — bounded warmup and checkpoint reference

This independent extension preserves the Round 81 suite, existing proof bank
context, and all registered certification statuses. No native implementation,
workflow, or automatic L4 promotion is introduced. It is not yet a full
reference HMC/NUTS implementation. `AxiomInferWarmupReference.Reference` is
intentionally outside the certified core namespace's source directory until
integration and the consolidated audit are reviewed.

## Reference contract

* `Moments.push`: exact Welford update for rational observations. The first
  and raw second sums satisfy the ordinary append laws, including the empty
  initial state, and the centered second moment cannot decrease. A window's
  diagonal estimate is the sample variance (floor applied) for at least two
  observations, otherwise the previous diagonal estimate (floor applied).
  This is a diagonal covariance estimate, not a proof of an HMC mass/inverse
  mass convention, or of floating-point stability.
* `Dual.push`: discrepancy averaging with weight `1/(t+t0)`, log step
  recommendation `mu-scale*hbar`, and averaging with a frozen weight. The
  schedule supplies positive rational scale and averaging coefficients. These
  can stand for approximations to `sqrt(t)/gamma` and `t^(-kappa)`, but
  their real approximation errors and the exponential map to actual positive
  HMC step sizes are not certified here. The finite rational recurrence is
  exact. The schedule does not claim to reproduce Stan's window-reset policy.
* `start`, `step`, `run`: admit dimension, gain, diagonal, acceptance and
  logical-address invariants. The observations are externally supplied
  transition results. An unresolved observation is `none`, not a rejection.
  A successful step advances exactly one logical transition. Production freezes
  all adaptation and uses the averaged log step; zero warmup preserves the
  initial log step and diagonal. The complete plan is immutable. `run` on an
  empty tape is the identity on the supplied state; callers must use checked
  `start` or `restore` rather than arbitrary state construction. No random
  source law, transition diagnostic completeness or convergence is inferred.
* `save`, `restore`, `encode`, `decode`, `restoreText`: version 1 canonical JSON
  with rational numerator/positive denominator pairs. The identity includes
  model/data revisions, parameter ordering, algorithm, backend, precision,
  run, chain and source; the full immutable plan is compared. Shape, counters,
  variance floors and moment invariants are checked. Noncanonical encodings
  are rejected. Identity strings must be bound to the actual model/data/tape by
  the integration layer. Structurally valid alterations are not cryptographically
  detectable; no authentication or filesystem-atomic persistence is supplied.
  Universal typed restore and replay theorems do not assert universal JSON
  parser correctness; serialized round-trip is exercised by executable tests.

## Local checks

From the repository root, using the existing pinned Lake/Lean environment:

```sh
python -m tools.warmup_reference_cases check
python -m unittest discover -s tests -p test_warmup_reference.py -v
python -m tools.audit_warmup_reference --out build/round82-warmup-audit
```

The audit output directory must be new. For a restored offline environment
that explicitly exports `MATHLIB_ROOT`, `PATH` and `LEAN_PATH`, the audit can
be invoked with `--direct`. It checks the pinned Lean and Mathlib revisions
and all eight dependency revisions, generates a fresh extension olean,
checks all guards with warnings as errors, and audits each theorem for axiom
dependencies. The direct offline route reuses pinned Mathlib oleans, not a
fresh dependency build. A fresh full-repository Lake audit is deferred.

The 264 executable guards use seven scenarios, independent two-pass batch
moments and an unrolled closed-form dual averaging oracle in Python Fraction
arithmetic, 50 exact state prefixes, 50 canonical JSON restores, 50 split
replays, 23 production-frozen checks, and invalid input/restore/failure cases.
The 45 theorem declarations are checked separately, including the exact
rational codec, first/second sum equivalence, bounds, wrong-address rejection,
state validity/cursor, frozen production, append/failure and typed restore. Additional universal results
prove the batch mean and centered sum formulas, the telescoping dual
discrepancy recurrence for arbitrary finite tapes, address injectivity,
successful start/restore soundness, canonical decode soundness, validity of
successful runs, and production adaptation preservation across any finite
successful run. Further guards check independent batch moments, failures
after a valid prefix, duplicate keys in otherwise valid JSON, and production
failures.
Four Python regressions cover generation consistency, oracle sanity, replay
coverage, and fail-closed axiom inventory checking.

## Gates deliberately left open

This extension exercises parts of the four deferred warmup adaptation vectors
and three checkpoint vectors from Round 81, not their complete integrated
sampler contracts. The original 26 deferred vectors remain blocked. In
particular, certified gain/exp coefficients, actual momentum/acceptance tape
and transition integration, warmup diagnostic state, model/source identity
binding, full JSON codec correctness, and native/IEEE correspondence remain
necessary. No previously registered scope is promoted.

The 91 outstanding Round 81 guards in Adaptive, Spectral and VIRun must still
be replayed against their exact import closure. Their source hashes have been
recovered and matched in local reconstruction, but no new execution result
is asserted for those guards. Continue with targeted reference proofs and
locally checked extensions before requesting the consolidated Actions run.

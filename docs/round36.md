# Round 36: certified safeguarded optimization stationarity runner

This increment is built on Round 35. The previous unfinished Round 36 work was not recoverable; this patch contains a freshly implemented and checked optimization increment, not a claim that all broad families have reached L3.

## Executable reference and proofs

`AxiomInfer.Optimization.StationarityRun` uses the actual existing safeguarded L-BFGS step and exact rational interval oracles. The new progress gate requires a certified coordinate strictly beyond half the positive target tolerance; stationarity is checked first at the full tolerance. The overlap prevents boundary cases from causing an unresolved result forever when gradient intervals tighten. An accepted progress step has guaranteed objective reduction at least `rate * tol^2 / 4`. Numerical attempts at the same iterate use the existing `tryLBFGSPrecisions` function; only a certified progress step changes the state or history.

`runStationarity` consumes a finite list of per-iterate precision lists and returns exactly one of `stationary`, `unresolved`, or `exhausted`, with the last certified state. With sound and tightening gradient enclosures, sound objective enclosures, a uniform smoothness upper model, positive rate and tolerance, the stated rescue-step conditions, and a lower objective bound, the proofs establish that a finite precision schedule of length `n` exists which returns `stationary` if

```
f(initial) - lower < n * rate * tol^2 / 4
```

The returned state has `|g_i| <= tol` in every coordinate. The proof does not compute a universal required precision budget; schedules are path-dependent and existential. If a supplied finite schedule is insufficient, the executable returns unresolved or exhausted without claiming stationarity. This is a scoped numerical L3 result for the guarded optimizer, not a global-optimum, arbitrary L-BFGS, general derivative oracle construction, or finite-hardware termination theorem. Broad optimization, RMHMC, SMC and VI family entries remain L0. No native Rust or L4 changes.

## Validation

Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: all 17 transitive project modules and the new module were freshly compiled directly using the restored Mathlib cache. All 10 new theorem axioms were audited; none outside `propext`, `Classical.choice`, `Quot.sound` occurred. All 13 new executable guards and all 92 existing Python regression tests passed. The previous Lean sources and dependency locks are unchanged. Static inventory was refreshed. This is a targeted check, not a fresh full Lake build or full repository audit; earlier evidence is retained, not newly verified.

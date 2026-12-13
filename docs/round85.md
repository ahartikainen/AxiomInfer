# Round 85: consolidated bounded pre-Rust reference campaign

This is a research extension, not a promotion of the existing Lean or native certification registry. All previously registered source hashes and test contracts remain unchanged. The new references are separately named so they do not silently substitute a simpler law for a complete algorithm. In particular, successful compilation of a finite example is not a proof of an algorithm family's convergence.

## Scope and next obligations

| Area | Executable/reference evidence | Still open for complete acceptance |
|---|---|---|
| Model oracle | Zero-dimensional and checked exact 2-D quadratic evaluations; identity/layout and derivative/HVP identities; independent dense matrix vectors | General model and support contracts, provider byte identity, IEEE nonfinite input, AxiomAD integration |
| Optimization | Checked rational Armijo and exact quadratic line search; finite-history L-BFGS; CG with a checked squared trust radius and curvature statuses; independent dense BFGS and matrix cases | General convergence, trust-region boundary solver and complete nonquadratic failure policy |
| NUTS | Recursive standard-normal slice-tree diagnostic, stop conditions, divergence, candidate enumeration and deterministic rank selection | Valid selection law under rerooting, continuous source, full dynamic NUTS transition and stationarity proof |
| RMHMC | Rotated symmetric 2-D spectral algebra, inverse/positive/repeated spectrum checks | Actual dense SoftAbs derivative and root/force/energy convergence across crossings and precision |
| Adaptation | Round 82 diagonal moments and dual averaging; actual standard-normal HMC transitions coupled to warmup; rational exponential enclosure midpoint with proved absolute error; frozen production | General-dimensional mass, actual dual-averaging coefficient enclosure, continuous momentum and uniform law, integrated adaptive checkpoint identity |
| VI | Round 84 two frozen models, positive Cholesky reference, analytic optimum, pathwise gradient, bounded precision and repeated batches | Original registered repeated-VI replay and full general ADVI/ELBO/stochastic convergence |
| SMC | Round 83 finite two-state bootstrap; Round 85 finite linear bridge and pilot-only scheduling; fixed production schedule and exact evidence law | Continuous posterior/evidence, general adaptive schedule and full stochastic independence contract |
| Addressed source and checkpoint | Finite fixed HMC tape, exact address lookup, source-bound canonical JSON checkpoint and split replay, failure checks | Continuous ideal source, source-law independence and null-boundary proofs, checkpoint across all algorithms and backends |
| Validation | Independent exact rational matrix/statistics oracles and generated guards, Lean proof inventory, resumable registered replay | Full frozen model protocol including SBC/transition invariance and acceptance of all deferred cases |

## Reproduction

Use the pinned Lean/Mathlib environment, not a newer unreviewed version. A fresh audit of the Round 85 extensions (both new layers) is:

```sh
python -m tools.audit_adaptive_reference --direct --out /tmp/axiominfer-round85-audit
```

The preceding Round 82–84 reference audits can also be replayed independently with `tools.audit_warmup_reference`, `tools.audit_finite_reference` and `tools.audit_vi_reference` (same `--direct --out` arguments, distinct output paths). The separate reports preserve the scope of each audit. Use `--base-audit` only to reuse a locally trusted completed Round 85 base audit; this mode reports the reused report and compiled hashes, not a fresh base compilation or authentication of arbitrary externally supplied compiled files.

The original pending 91 guards are separate. A local replay with durable per-module and per-shard receipts is:

```sh
python -m tools.replay_pre_rust_shards --out /tmp/axiominfer-pending --shard-size 1 --max-seconds 3600
```

Resume with exactly the same group selection and shard size:

```sh
python -m tools.replay_pre_rust_shards --out /tmp/axiominfer-pending --shard-size 1 --max-seconds 3600 --resume
```

Timeouts and failed receipts never count as passes. The replay driver checks the source registry, pinned environment, and cached artifact/log hashes. It is local regression evidence, not formal certification or authentication of untrusted artifacts. The original VI attempt with a matching compiled cache timed out on the first guard; it does not close any of the original 91. The large dependency closure and constrained local memory remain practical blockers. Do not remove the 26 deferred acceptance vectors or promote any of the 126 open gates. Native L4 remains empty. No Rust implementation or GitHub Actions change is included.

For the new reference oracles:

```sh
python -m tools.consolidated_reference_cases
python -m tools.adaptive_reference_cases
python -m unittest discover -s tests
```

Rebuilding fixtures must reproduce the checked-in bytes. Existing registry verification must remain passing. The numerical policy is exact rational arithmetic with explicit approximation bounds, not an IEEE guarantee.

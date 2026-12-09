# AxiomInfer

Lean-first statistical inference, using AxiomAD for automatic differentiation and
Rust for future native CPU/GPU execution. **Initial research scaffold; no sampler
is released or fully verified yet.** The source contains exact-real proof scripts;
the exact fixed-length HMC kernel now has checked mathematical volume-preservation,
phase-space and marginal detailed-balance and target-invariance proofs under
explicit measurability, odd-velocity and normalization hypotheses. The executable
native implementation, Gaussian momentum realization and numerical guarantees
are not established. See `docs/algorithms.md` and the audit report for scope.

## Build and audit

The project uses Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, matching the AxiomAD toolchain.
Install Elan and use the repository's `lean-toolchain` file. From the repository:

```sh
lean --version
lake exe cache get
lake build
python tools/audit_proofs.py
python -m unittest discover -s tests -v
```

On Windows use `py -3` in place of `python` if necessary. The committed `lake-manifest.json` locks the transitive dependency revisions from
the matching Mathlib checkout. Use `lake update` only for intentional dependency
changes. CI runs the same checks.
`verification/local/audit.json` records actual theorem audit results and source
fingerprints for the checked checkout. The static inventory itself is not a proof certificate.

## Initial algorithm targets

| Family | First targets | Subsequent work |
|---|---|---|
| MCMC | finite MH reference, Euclidean HMC, dynamic multinomial NUTS, SoftAbs RMHMC | MALA, Gibbs, other kernels |
| Optimization | gradient descent + backtracking, L-BFGS, trust-region Newton-CG | constrained and stochastic optimization |
| VI | mean-field Gaussian ADVI, full-rank Gaussian ADVI | low-rank and flows |
| SMC | annealed/tempered SMC, bootstrap particle filter | adaptive tempering, particle MCMC |

HMC, NUTS and SoftAbs RMHMC are the principal sampler deliverables. Metropolis is
foundational rather than the intended default. Every algorithm starts as a
mathematical contract and exact reference transition, then executable Lean,
numerical analysis, and only then native Rust refinement. Algorithms can progress
independently. No Rust implementation is introduced in this patch.

## Layout

- `AxiomInfer/Core`: typed model and derivative contracts.
- `AxiomInfer/Probability`: finite kernels and Mathlib measure-level contracts.
- `AxiomInfer/MCMC`: MH, exact HMC shears, NUTS weights, SoftAbs geometry.
- `AxiomInfer/Numerics`: certified comparison, FP32/64/128 configuration.
- `AxiomInfer/Execution`: random addresses, scheduling, tape ownership.
- `AxiomInfer/SMC`, `Optimization`, `Variational`: mathematical foundations.
- `AxiomInfer/Inference.lean`: family choices, capability and execution plans.
- `verification`: source theorem inventory and explicit open obligations.
- `benchmarks`: model and comparison design (no measured benchmark yet).
- `docs`: algorithm, execution, precision, and verification contracts.
- `tests`: independent exact-rational smoke tests, not proofs of Lean or Rust.

Read [algorithm contracts](docs/algorithms.md), [execution and precision](docs/execution.md),
[verification policy](docs/verification.md), and [API](docs/api.md).
The AxiomAD integration is currently conditional on exact derivative oracles;
no external AxiomAD dependency is silently fabricated. Pin the actual AxiomAD
revision when the integration API and repository are available.

License: Apache-2.0.

### Scoped verification levels

See [the level inventory](verification/levels.json) and
[verification policy](docs/verification.md). The first L3 components are
fixed-point outward rounding and checked signed-64-bit log-MH decision,
not full floating-point samplers. Exact HMC with diagonal Gaussian momentum
has a mathematical invariance theorem. The native L4 registry is empty.

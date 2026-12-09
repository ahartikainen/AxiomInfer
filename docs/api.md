# Intended API (not implemented in Rust yet)

A stable low-level interface separates model, algorithm state, transition,
randomness, adaptation, result and execution. Do not make every inference family
implement an MCMC-specific trait. Rust API sketches are design only.

```rust
trait Kernel {
    type State;
    type Config;
    type Stats;
    fn init(&self, position: &[f64], rng: &mut RandomStream)
        -> Result<Self::State, InferenceError>;
    fn step(&self, state: &Self::State, rng: &mut RandomStream)
        -> Result<(Self::State, Self::Stats), InferenceError>;
}
```

The generic native scalar/backend abstraction is designed later; `[f64]` above
is just a CPU-reference example, not a restriction to binary64. A failed step
must define whether it is an actual valid holding transition or terminates the
run; never convert arbitrary errors to successful rejected proposals.

High-level builders: `model.sample().algorithm(Nuts::default())`,
`model.optimize().algorithm(Lbfgs::default())`,
`model.variational().algorithm(MeanField::default())`,
`model.smc().algorithm(Annealed::default())`. Execution/precision plan, seed,
chain/particle count, warmup, draws, storage and diagnostics are separate options.
Use an explicit `Auto` selector that reports the chosen plan and evidence; expose
manual overrides with accurate verification status. Support single-step,
checkpoint/restore, incremental continuation and streaming results; distinguish
warmup from posterior samples. Store parameter order, transformations and units.

Model capability shapes for D dimensions and B batched positions:

| Operation | Input | Output |
|---|---|---|
| value | (D,) | scalar |
| gradient / fused | (D,) | (D,) or scalar + (D,) |
| HVP | (D,), (D,) | (D,) |
| Hessian | (D,) | (D,D) |
| metric derivative | (D,), direction (D,) | operator / matrix action |
| batch value/gradient | (B,D) | (B,), (B,D) |

Result families McmcFit, OptimizationFit, VariationalFit, SmcFit each include
algorithm-specific output, diagnostics, timings, configuration, numerical
certificate status, proof/build revision and RNG scheme. Python bindings later:
NumPy/dict and xarray Dataset/DataTree interoperability, no required ArviZ.

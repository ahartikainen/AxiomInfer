# Pre-Rust reference readiness

This suite is an additive checkpoint, not a change to the verification levels.
A green fixture audit is necessary but does not establish a general theorem,
complete reference implementation, or native L4. The registry maps every existing
scope and research obligation to concrete acceptance checks; the links to cases
are related evidence, not proof discharge. Existing proof-bank evidence remains
unchanged.

## Run locally

Use the repository-pinned Lean and Mathlib toolchain. From the repository root:

```sh
python -m tools.pre_rust_fixtures check
python -m tools.audit_pre_rust check
python -m tools.audit_pre_rust status --require-ready
python -m tools.audit_pre_rust audit --out build/pre-rust-audit
```

The readiness command deliberately exits nonzero while reviewed closure evidence
is missing. The audit directory must not already exist. The audit runs the Python
regressions, builds the actual Lean import closure, then evaluates each guard with
strict warnings. It records incomplete, failed and successful groups separately.
Keep the development workflow unchanged until the consolidated campaign is ready.

To intentionally revise fixtures or requirements, edit their generators and run
`python -m tools.pre_rust_fixtures generate` followed by
`python -m tools.audit_pre_rust refresh-registry`. Review the diff. Regeneration is
not a verification operation.

## Portable oracle data

`verification/pre-rust/fixtures.json` contains typed inputs, expected outcomes and
stable case IDs. Rationals are exact numerator/denominator strings; enclosure
cases test containment or a stated bound rather than floating-point equality.
Each case is also generated as a guard calling an actual Lean reference API.
Expected arithmetic values are independently calculated in Python. These fixtures
can later drive a Rust test adapter without treating the Rust implementation as
its own oracle. The cases are finite regressions, not exhaustive proofs over all
inputs.

`verification/pre-rust/models.json` freezes six analytic model fixtures and a
proposed statistical validation protocol. Python checks the analytic quantities
independently; it does not yet execute a general inference backend against them.
The statistical checks remain pending until an executable complete reference
runner and independently reviewed reference distributions are available. Fix the
protocol before looking at results; do not tune seeds, thresholds or bins to pass.

## Readiness boundary

The requirements registry tracks reference and numerical completeness separately
from native implementation, dependency, and build certification. For each scope,
review the complete mathematical contract, actual executable refinement,
numerical guarantees and documented assumptions, in addition to the test results.
Require evidence for full algorithms, including initialization, warmup, precision
refinement, failure/exhaustion, state and random-source semantics. Scope-specific
checks and unavailable suites remain open until actually implemented and verified.
A future reviewed evidence format must close those gates; editing a status field
or passing all guards cannot do so. The current gate intentionally fails closed.

Native provider/FFI correspondence, machine arithmetic, generator implementation,
ownership, parallel/GPU execution and native performance are deferred until Rust
exists. Freeze the reference contracts first. The same fixtures should then be
reused for native differential tests, with actual implementation refinement
proofs and independent distribution checks. No native L4 claim follows from
passing this suite.

## Extended acceptance coverage (Round 81)

The original eleven conformance modules and 455 stable case IDs remain
unchanged. The additional modules exercise previously uncovered scopes and
actual bounded multi-stage runners. In particular, there are independent
analytic mixed-polynomial derivatives, exact rational MH rank tables, permuted
outward-rounded sums, exhaustive small reroot certificates, inverse-BFGS
matrix oracles, fixed-tape quadratic HMC prefix/suffix replay, stochastic
Gaussian VI steps, exact two-stage finite-particle evidence, adaptive and
bootstrap/annealing execution, dyadic/Gaussian tape refinement, guarded
stationarity outcomes and small dense spectral certificates.

All registered scopes now link to executable fixture IDs. A related fixture
is **not** an assertion that the scope's full algorithm, every input domain,
or its probability law has been tested. The audit counts a group only when
its generated Lean source actually compiles and its guards pass. A timeout,
failed build, or unrun group must not count as passing.

| Remaining reference acceptance suite | Exercised portions | Still required before full Rust |
| --- | --- | --- |
| Model oracles | Mixed polynomial derivatives, independent analytic models | General model identity, shape, constraints, and certified arbitrary-model provider |
| Dense RMHMC convergence | Small spectral/residual certificates and root enclosures | Concrete narrowing and full provider round-trip convergence, including noncontractive/excluded regions |
| Adaptation | Fixed kernel parameters only | Implement dual averaging, mass adaptation and frozen warmup/production state; verify boundary, short and singular warmup |
| Complete NUTS | Finite stopped dyadic trees and reroot law checks | Actual dynamically grown Hamiltonian trajectory, divergence and complete weighted transition with same draw source |
| Optimization | Bounded L-BFGS, analytic diagonal iterations, guarded rescue and stationarity | General line-search/curvature/trust-region convergence and nonconvex stationarity; no universal optimum claim |
| Complete VI | Fixed-noise bounded mean-field/full-rank updates | Whole stochastic schedule, assumptions, general models and convergence |
| Complete SMC | Finite particle runs, adaptive choice, bootstrap, frozen pilot schedules | Complete joint-source laws, independently validated continuous models and variance/evidence guarantees |
| Ideal source | Nested dyadic cells and finite Gaussian tapes | Independence/address contract and all remaining continuous-source refinement obligations |
| Model validation | Analytic expected values and finite exact enumeration | Execute complete reference samplers/optimizers against frozen analytic and SBC protocols |
| Checkpoint | In-memory fixed-tape HMC prefix/suffix replay | Versioned serialization, configuration/model identity, logical source state, failure-atomic restoration and warmup boundary |

Before implementing general native inference, missing APIs must be implemented
in Lean or covered by an explicitly frozen reference contract, and the proof
obligations and end-to-end checks must be reviewed. Do not mark the suite ready
by changing a JSON status. In particular, the checkpoint and adaptation APIs
are not currently supplied by these fixtures. No mocked output substitutes for
an unavailable algorithm. No new Actions workflow is introduced by this round.

`verification/pre-rust/deferred-cases.json` records concrete acceptance inputs
and required outcomes for the still-unimplemented or incomplete reference
suites. These are separately counted, explicitly blocked, and not executable
guards. The registry rejects an attempt to relabel one as passed. They must
be converted to actual tests against reviewed implementations before the
readiness gate may be reconsidered.

### Repeated VI execution (Round 91)

The Round 90 hosted trace showed that re-reading the first full-rank VI state
cost about as much as initially reading it; the second gradient collection
already took 11 seconds. The pinned Lean 4.36 compiler's generated C revealed
why: the previous `freeze` returned `Fin n → A`, so eta expansion moved
`Array.ofFn` into each coordinate call, even with `@[noinline]`. The mathematical
`freeze_eq` theorem was correct; the intended runtime sharing was not achieved.

`AxiomInferVIReference/PackedStochastic.lean` keeps `Vector` data through the
scale, factor, gradient, batch and readout boundaries. Only after a successful
step are the already-materialized vectors exposed through the original public
state's function-valued fields. Bounds are carried by the vector type. The
proofs compare the packed operations to the original rational interval
operations and complete stochastic runs, not to the analytic optimum alone.
The original case IDs, exact guard predicates, step counts, noise and tolerances
are unchanged; the historical eager source and its proofs are retained.
The hosted audit checks both proof inventories and the same 17 guards.

The partial Round 90 VI receipt had 11 successful guards, six timeouts and 13
successful axiom checks but no final context check because the run was cancelled.
It must not be used as a complete verified receipt. This change does not close
any reference, numerical or native L4 gate automatically.

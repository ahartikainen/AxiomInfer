# AxiomInfer

Lean-first statistical inference, using AxiomAD for automatic differentiation and
Rust for future native CPU/GPU execution. **Research library; no production sampler is released.** Exact fixed-length HMC
with diagonal Gaussian momentum has checked mathematical invariance under stated
hypotheses. The finite integer-weight MH reference now has an executable rank
transition and exact conditional finite-source probability law. Shared certified
rational arithmetic, HMC interval transition/caching, local NUTS tests, scalar
SoftAbs/residuals, L-BFGS/Armijo, VI and SMC subroutines have scoped numerical L3
results. These do not certify complete continuous samplers or actual hardware.
The experimental Rust primitives are not a certified sampler backend. No native L4 is claimed. See the audit and scope ledger.

<!-- verification-progress:begin -->
## Verification progress — whole library

[![AxiomInfer whole-library verification atlas: 0 L4 scopes; 378 open closure gates](docs/verification-progress.svg)](docs/verification-progress.html)

**0 registered L4 scopes** · 63 reference scopes · 378 open closure gates · 32 major obligations. **Whole-library L4 remains open.** Latest reviewed development audit: [run 49469826423](https://github.com/ahartikainen/AxiomInfer/actions/runs/49469826423).

[Interactive offline dashboard](docs/verification-progress.html) (download the HTML and open it in a browser). Each circle is one item in its inventory; click to inspect the scope, dependencies, evidence and remaining work. Colors follow AxiomAD: green is registered native L4 for that exact scope, blue is L3, purple L2, amber L1, grey L0 or unassessed. Outlines show supporting evidence, not certification. Counts across overlapping inventories are not a completion percentage.

Regenerate both views after registry changes or successful development audits:

```sh
python scripts/update_verification_progress.py
# After a successful development audit (requires gh and the audited commit locally):
python scripts/update_verification_progress.py --record-run RUN_ID
python scripts/update_verification_progress.py --check
```

See the [dashboard maintenance notes](research/progress/README.md).
<!-- verification-progress:end -->

## Project direction and local development

- [Project direction and release milestones](docs/project-direction.md): what
  the completed inference library should provide and the correctness chain.
- [Agent instructions](AGENTS.md) and [local workflow](docs/local-agent-guide.md):
  proof standards, validation, evidence and local patch delivery.
- [Prioritized work packets](research/agent-work/packets.json): bounded tasks
  tied to the existing L4 worklist, obligations and acceptance cases. These
  are routing instructions, not certification claims.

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
independently. Native candidate primitives are tracked separately from certified scopes.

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
[verification policy](docs/verification.md). Round 5 extends the original fixed-grid/Int64 certificates to executable
rational intervals, exponential, local nearest-even binary rounding and
algorithm-specific numerical subroutines. Integer MH is an exact finite rank
reference; HMC interval outputs enclose the ideal phase state under certified
oracle contracts. See the precise scope and limits in the level inventory.
The high-level NUTS, SoftAbs RMHMC, optimization, VI and SMC algorithms still
have incomplete full-algorithm obligations. The native L4 registry is empty.

Round 6 scoped numerical algorithm contracts and their limitations: [docs/round6.md](docs/round6.md).

Round 7 extends the scoped Lean-only results to finite rational MH, finite
multistage SMC, repeated quadratic HMC readout, finite reroot certificates,
diagonal quadratic descent convergence and certified pure batch/cache paths.
See [Round 7 contracts and native refinement gate](docs/round7.md). No native
L4 is claimed.

Round 11 extends Gaussian rejection to independent vector refresh and
connects the capped static-HMC reference to the invariant ideal kernel.
See [Round 11 contracts and limitations](docs/round11.md).

Round 36 adds a certified tolerance-gated safeguarded L-BFGS runner with
separate terminal outcomes and a conditional finite-schedule stationarity
guarantee. See [docs/round36.md](docs/round36.md) for the exact L3 scope and
remaining limitations.

Round 37 integrates the raw independent Gaussian source with the certified
mean-field and full-rank ADVI parameter updates and same-tape precision
search. See [docs/round37.md](docs/round37.md) for the scoped L3 contract.

Round 38 strengthens the existing fixed-schedule continuous SMC L3 scope
with multistage second-moment propagation, a nonasymptotic variance bound
and evidence convergence in probability. See [docs/round38.md](docs/round38.md)
for the exact hypotheses and remaining limitations.

Round 39 adds normalized fixed-schedule SMC concentration and consistency, and
compatible predictable adaptive scheduling with genuine stage skips and a
multistage second-moment bound. See [docs/round39.md](docs/round39.md) for
the precise mathematical results and open adaptive execution contracts.

Round 40 adds a scoped L3 adaptive continuous SMC reference, including
certified ESS decisions, genuine skips, same-tape interval refinement and
conditional whole-run precision resolution. See [docs/round40.md](docs/round40.md)
for assumptions and remaining family-level gaps.

Round 41 adds scoped L3 bootstrap filtering for fixed observations, including
forward Bayesian measure semantics, marginal-likelihood recursion, normalized
consistency, and same-tape numerical filtering. See [docs/round41.md](docs/round41.md).

Round 42 adds scoped L3 independent-pilot grid annealing, with a certified
ESS selector, invariant tempered targets and same-tape numerical production.
See [docs/round42.md](docs/round42.md).

Round 43 adds scoped L3 separable polynomial RMHMC enclosures and a certified local generalized leapfrog step.
See [docs/round43.md](docs/round43.md).

Round 44 adds sign-independent SoftAbs metric and slope bounds across
zero curvature, integrated into the separable polynomial local solver,
and scoped L3 dense symbolic derivative enclosures for coupled rational
polynomial models. See [docs/round44.md](docs/round44.md).

Round 45 adds scoped L3 dense SoftAbs Hamiltonian enclosures for coupled
polynomial models, using certified whole-box spectral residuals and
collision-safe divided differences. See [docs/round45.md](docs/round45.md).

Round 46 strengthens the dense SoftAbs Hamiltonian L3 scope with residual-aware true spectral hull, centered Frechet derivative enclosure and sound non-widening intersection. Actual model-specific position and momentum derivatives of the Hamiltonian and full Frechet differentiability of the metric. Model-derived whole-region kick and drift Jacobian contracts and refined force and velocity oracles. See [docs/round46.md](docs/round46.md).

Round 47 certifies a coupled polynomial generalized leapfrog local step and canonical dense momentum refresh with a scoped L3 claim. See [docs/round47.md](docs/round47.md).

Round 48 identifies the symmetric-factor momentum density and model-specific guarded invariant kernel. See [docs/round48.md](docs/round48.md).

Round 49 verifies partial-energy guarded acceptance and conditional strict-decision progress; missing energy stays unresolved. See [docs/round49.md](docs/round49.md).

Round 60 retains all 277 accepted exploratory bank proofs. Round 61 stages those
winners in the opt-in `AxIProofs` library for a joint kernel and axiom audit, without
claiming native L4. See [integration and audit instructions](docs/round61.md).

Round 62 retains the successful 277-module joint audit and connects its gradient
and HVP transport lemmas to a model-bound provider interface and fallible
rational interval HMC reference. See [Round 62](docs/round62.md). Native
AxiomAD binding and L4 remain open.

Round 63 adds a staged [model-bound SoftAbs/RMHMC provider extension](docs/round63.md).
Its dependency closure, theorems and executable smoke checks do not certify
native L4.

Round 64 repairs the RMHMC provider audit's metric-symmetry and interval-energy
proofs; all 20 provider theorems and ten smoke checks pass locally. See [Round 64](docs/round64.md).

Round 65 retains the successful Round 64 remote audit and stages
[automatic model-bound RMHMC root planning](docs/round65.md). Native L4 remains
open.

Round 66 retains the successful automatic RMHMC root audit (15 theorems)
and restores the full AxiomInfer name in Actions titles and new artifacts.
Historical Lean import paths and evidence remain unchanged. See
[Round 66](docs/round66.md). No native L4 scope is promoted.

Round 67 stages automatic forward/reverse RMHMC branch matching and finite
matched trajectory refinement. See [Round 67](docs/round67.md). Exact per-step
inverse witnesses do not
yet certify a globally reversible transition policy or native L4.

Round 68 retains the successful round-trip audit and stages the
[fixed-policy RMHMC transition adapter](docs/round68.md). Its exact guarded
phase law is conditional
on a certified fixed branch; numerical noncompletion and native L4 remain open.

Round 69 retains the successful fixed-policy audit and stages automatic
[stable-policy initialization](docs/round69.md) using uniform strict root
certificates and smooth-Hamiltonian derivative blocks. Model regularity, numerical
termination and native L4 remain separate obligations.

Round 73's model-bound Gaussian refresh and position-law audit is retained
in Round 74. The [RMHMC completion extension](docs/round74.md) uses the
fixed-branch exclusion oracle as a fallback and provides conditional
same-tape numerical completion.
No native L4 claim or unconditional convergence claim is made.

Round 76 stages [certified logarithm convergence and joint-source completion](docs/rm-convergence.md).
Round 77 removes repeated read-only historical validation within a single
traversal, without reusing checks across compilation or accepting incomplete
reports. See [Round 77](docs/round77.md).
Round 78 retains the completed convergence audit and stages [convergent Gaussian tapes](docs/round78.md) with a direct-log momentum and position provider.

### Current GitHub Actions entry points

* **AxiomInfer CI**: core Lean and Python regression checks.
* **AxiomInfer proof batch**: exploratory bank selected by `manifest=current`.
* **AxiomInfer verification**: integrated proof library audit.
* **AxiomInfer development audit**: consolidated pre-Rust replay (Round 87)
  and the existing convergent Gaussian provider audit. The default needs no input.
  The heavy registered VI, adaptive SMC and spectral groups and the staged
  Round 82–86 reference audits run independently. See [Round 87](docs/round87.md).
  Round 94 defaults to [dependency-aware incremental replay](docs/round94.md);
  choose `full` for an independent fresh audit of every suite.

Prior provider workflow names in the historical round notes are archival. Their
definitions are in `research/workflow-archive/`; the active development audit
retains the Gaussian provider dependency audit.

For the hosted development audit, download only the combined
`zip-AxiomInfer-development-evidence-<run-id>-<attempt>` artifact. See
[Round 90 verification diagnostics and evidence collection](docs/round90.md).

Round 89 adds an [eager VI equivalence and acceptance campaign](docs/round89.md)
with a continuous Beta–Bernoulli oracle and a source-bound review of all 26
frozen deferred acceptance specifications. The development audit replays the
unchanged registered VI expectations and includes the new proof inventories.

### Native L4 campaign (Round 93)

See [the full L4 campaign worklist](docs/l4-native-campaign.md). The initial
`native/` crate contains bounded exact-integer CPU-serial building blocks, not a
certified sampler backend. All 378 certification gates remain open. The existing
development audit now includes a native candidate build and its Lean models,
without promoting any L4 claim.

Round 96 extends native candidate evidence with exact full-module release MIR
matching and trap-aware typed word semantics for the ten existing primitives.
See [the MIR bridge and its trust boundary](docs/round96-mir-bridge.md).

Round 98 adds a [checked signed-MIR decoder and typed interpreter](docs/round98-checked-mir.md)
for the three checked signed-integer functions. This is a fixed-subset Lean
translation and execution proof with explicit compiler and text-normalization
boundaries, not a native L4 certificate.

Round 99 stages checked unsigned word MIR execution for bounded-rank sampling
and both address-codec functions. See [the word MIR contracts and limitations](docs/round99-word-mir.md).

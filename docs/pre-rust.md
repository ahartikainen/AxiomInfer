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

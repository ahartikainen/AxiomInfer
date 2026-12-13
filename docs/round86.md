# Round 86: registered replay and integrated reference obligations

This round prioritizes actual documented gaps rather than treating total test
counts as readiness. It does not change any original registered fixture,
source dependency, proof evidence, or certification gate.

## New executable references

* `StoppedWindow`: a canonical, exact rational stopped-dyadic window with a
  fixed absolute energy ceiling, endpoint/momentum-sum node checks, and an
  independent top-down partition. It uses the existing integer rank selector
  and proves its exact rank multiplicities, normalized conditional masses,
  positive selected weights, exclusion outside the ceiling, inverse-anchor
  reconstruction and reverse-offset pairwise balance. The Python oracle uses
  bottom-up maximal admissible ancestors and a separate leapfrog matrix.
  This is **not** a proof of the earlier Round 85 slice-tree diagnostic or of
  Stan NUTS. The weight function is an exact supplied integer function; the
  equivalence to the full continuous Boltzmann-weight kernel, source law and
  numerical refinement must still be proved. The absolute ceiling is fixed
  under rerooting; a root-dependent ceiling would need another argument.
* `AdaptiveCheckpoint`: actual Round 85 adaptive HMC transitions retain all
  diagnostics, warmup/mass/averaging state, counters, configuration (including
  numerical policy), and the actual finite tape. The runner proves split and
  resume, failure-prefix, structural admission and diagnostic append laws.
  Canonical JSON roundtrips are executed at every tested split including 12
  warmup updates with windows ending at 3, 7 and 12, followed by 3 production
  draws. Coherently forged but structurally valid bytes are not authenticated;
  the wire law is tested, not a theorem about Lean JSON serialization. This
  remains a one-dimensional supplied-tape rational reference.
* `TrustBoundary`: exact rational bisection of the trust-region ray keeps one
  feasible and one strictly outside endpoint, with proved width halving.
  Actual CG uses the existing interior step or a checked boundary fallback
  for crossings and nonpositive curvature. Success has strict descent and
  a feasible point. This is a conservative inside endpoint, not a global
  trust-region optimizer or an exact irrational root; insufficient bracket,
  invalid state, no descent or insufficient budget fail explicitly.

The fixture JSON links each test to related original acceptance IDs. Those
links are **not closure receipts** for the complete deferred specifications.
The 26 deferred vectors and 126 reference/numerical gates remain unchanged.
Continuous random-source/AD/RMHMC refinement, general convergence, complete
reference SBC, and native correspondence still require separate evidence.

## Reproduction

Fresh reference audit with the pinned environment:

```sh
python -m tools.round86_cases
python -m tools.audit_round86 --direct --out /tmp/round86-audit
python -m unittest discover -s tests
python -m tools.audit_pre_rust check
```

A shorter local audit can reuse the completed, locally trusted Round 85
adaptive audit and its matching base report via `--reuse-adaptive` and
`--reuse-base`. Their source contexts and base artifact hashes are checked;
new modules and tests are compiled fresh. This does not authenticate arbitrary
compiled artifacts or claim a fresh previous-dependency replay.

The original VI group timed out in the constrained local environment; four
unchanged registered empty-run guards were separately replayed successfully
against the hash-checked prior compiled closure. These are `virun-001`,
`virun-002`, `virun-009`, and `virun-010`. The original full group remains
incomplete. The new `tools.replay_registered_subset` command can reproduce
exact guard subsets using a locally trusted cache and matching source/olean
receipt. It does not promote a group or change the registered tests. For
fresh closure builds, use `tools.replay_pre_rust_shards` as in Round 85.

No GitHub Actions workflow changes or native code are included.

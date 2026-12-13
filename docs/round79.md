# Round 79: consolidated L4 convergence campaign

Development continues locally across independent proof groups; no manual
GitHub Actions run is required at this stage. This is a staged reference
extension, not a promotion to native L4. The four active workflow definitions,
277 historical accepted proof-bank records, existing core and historical
provider registries are unchanged. The campaign registry is deliberately
separate. It inventories all 63 scopes, 32 research obligations and 378
currently open scope-level gates, and binds the exact module dependency
closure and theorem targets to source hashes.

## Reference proofs added

* `Interval`: convergence of the actual outward dyadic regrid, rounded finite
  sums, dot/matrix-vector products, positive reciprocals and divisions.
* `Elementary`: square-root bisection and exponential-series convergence for
  the existing rational evaluator, including interval input. The exponential
  proof requires a fixed number of range parts sufficiently large for the
  exact input, not arbitrary range reduction. Positive square-root arguments
  are eventually admitted; the zero-boundary proof additionally requires
  nonnegative input bounds.
* `RawSource`: measurable right-closed uniform cells, narrowing endpoints,
  null Gaussian ties via the ideal product source and finite-tape tightening.
* `RawTape`: exact dyadic cell mass, coherent parent/child prefixes, and
  almost-sure completion of the actual finite Gaussian vector evaluator under
  the ideal independent uniform source, with the original fixed signs. This
  does not prove that native pseudorandom words realize the ideal source.
* `Residual`: the actual vector residual certificate tightens given convergent
  iterates and certified map evaluations and a fixed contraction below one.
  This is not yet a termination proof for the model-dependent root solver.
* `Resampling`: the same uniform enclosure source resolves categorical
  resampling almost surely with converging weight enclosures and positive total
  weight; positive normalization eventually succeeds and converges. Zero
  total weight is not certified by these statements.

The local validation bundle records which declarations actually compiled and
passed their axiom checks. The registry itself is a list of obligations and
source hashes, not a self-issued proof receipt. The independent audit script
can replay the entire extension as a batch. It is staged for later integration
into the permanent development audit; no extra workflow was introduced.

* `HMC`: precision-indexed vector oracles, convergence of actual interval
  kicks, drifts, leapfrog and fixed finite integration, momentum flip,
  diagonal linear trajectories and the identical cached implementation.
  Strict integer-grid MH decisions and the actual finite trajectory
  transition resolve under convergence and non-tie assumptions.
  For general model gradients/velocities, oracle convergence is a separate
  hypothesis; it is discharged here only for diagonal rational linear maps.

## Remaining work before a consolidated L4 audit

The existing workplan and AxiomAD reuse registry are the authoritative lists
of research obligations. In particular:

1. Bind the new arithmetic and ideal-source convergence to actual algorithms.
   For RMHMC, prove spectral matrix functions, including metric derivatives
   through repeated eigenvalues, converge with concrete enclosures. The
   existing residual-aware metric-derivative enclosure uses one common
   divided-difference interval over the entire spectrum; that interval need
   not shrink merely because the spectral residual is small. A tighter
   certified matrix-function derivative evaluator is needed. Prove convergence
   of the actual fixed-policy root iteration from the concrete oracle and
   then joint-source almost-sure completion; keep genuine guard exclusions
   distinct from unavailable arithmetic.
2. Close full-reference gaps in HMC/NUTS trajectory, tree selection and
   adaptation; probability and mixing assumptions; optimization line search,
   L-BFGS and trust region; stochastic VI; and full adaptive SMC including
   extinction, ESS and ancestor/mutation laws. Reuse shared proofs only where
   the actual implementation and domains match.
3. Pin the exact AxiomAD revision and prove the provider adapter: graph/model
   identity, derivatives including Hessians/HVP/third derivatives where used,
   shape and numerical contracts, ownership and failure semantics. The reuse
   registry is a planning input, not an already audited native dependency.
4. Implement the native CPU-serial algorithms and RNG contract, extract and
   verify their source/IR and compose refinement with checked numerical
   semantics. Distinguish ideal randomness from a concrete pseudorandom
   generator. Verify the capability planner and only subsequently cover
   parallel and accelerator backends; do not claim unsupported backends.
5. Close build/dependency attestation and actual validation/benchmark evidence
   against the resulting checked implementations. Recheck all applicable
   source and theorem targets in a consolidated audit only after the remaining
   proof work is ready.

All six maturity gates per registered scope remain open. No number of
auxiliary convergence theorems alone can discharge the native gates. The
campaign registry does not modify the existing L0/L3 maturity levels.

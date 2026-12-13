# Round 89 — eager VI and scoped acceptance campaign

## Repeated VI

The hosted Round 87 run timed out on the eight original guards at three and
six iterations. The new `AxiomInferVIReference.EagerStochastic` module
materializes finite vectors and matrices behind non-inlined array boundaries.
It caches optional scale evaluations, affine/model results, gradient batches,
readouts and updated coordinates. Array accesses carry their bounds; there is
no default value on failure. The original exact rational interval operations,
tolerances, noise batches, step sizes, and all-or-nothing failures are retained.
Thirteen theorems establish extensional equality of the eager helpers, each
whole step, and arbitrary repeated runs with the original definitions. The
original core sources and all 1,037 frozen case IDs and expected values stay
unchanged. Only the VI fixture's implementation helpers and import change.
The hosted VIRun job now checks the equivalence theorem axiom inventories.

## Continuous Beta–Bernoulli reference

`BetaEvidence` computes rational integrals of `x^a * (1-x)^b` on `[0,1]`
for natural exponents and connects these values to actual real-valued interval
integrals. Ordered observations update normalizing constants exactly.
The reference proves the update's positivity, normalizer telescoping,
counts, split replay and posterior mean/variance integral identities.
The independent Python generator uses factorials, not the Lean difference
recurrence. It supplies 137 guards, including the frozen Beta(2,3) model
with seven successes and three failures (evidence 2/3003, mean 3/5,
variance 3/200). This is an analytic continuous oracle, not a proof of an
actual continuous particle population or adaptive SMC law.

## Acceptance and readiness

`verification/pre-rust/acceptance-review.json` records all 26 original
acceptance specifications with canonical spec hashes, explicit case IDs and
proof names, and remaining gaps. Three bounded frozen-vector candidates
(empty model, finite HMM, analytic Gaussian VI) are eligible for independent
review only after all linked evidence passes. Nineteen have narrower evidence
and four lack linked executable evidence. The collector writes
`pre-rust-summary/acceptance.json` in the same combined evidence bundle.
It uses only passing case IDs and audited theorem names from verified receipts,
never a suite total or an invalid receipt. It cannot certify a scope.

The 63 reference and 63 numerical gates, the 252 native gates, the four broad
L0 families, and the 59 existing scoped L3 claims are unchanged. Continuous
randomness/SBC, RMHMC implicit-root branches, general optimization and VI/SMC
convergence, native source/refinement and dependencies still require evidence.
The full Rust implementation and performance campaign remain gated on the
reference/numerical review; this patch does not change native source or assert
family-wide L3 or native L4 completion.

## Next audit

Run **AxiomInfer development audit**, with no manual inputs, after applying
and pushing this patch. The matrix includes the original 91 heavy guards,
2,168 previously staged guards, 137 Beta guards, and 311 theorem axiom audits
(287 earlier + 13 eager VI + 11 Beta). Download only the final
`AxiomInfer-development-evidence-<run-id>-<attempt>` artifact. No individual
suite artifacts are needed unless investigating a retry.

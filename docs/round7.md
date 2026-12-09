# Round 7: scoped L3 transition and multistage refinement

The scope ledger is not an algorithm completion percentage. This round adds
four L3 scopes and promotes three existing scopes, under their explicit premises.
The complete general-real MH, HMC, NUTS, RMHMC, optimization, VI and SMC targets
still have open obligations. No Rust files or native L4 claims are added.

## Finite rational MH

Exact common-denominator scaling avoids approximate rational target/proposal
weight quantization. The checked entry rejects negative weights and nonpositive
total mass. The integer-rank transition is total for valid ranks and its
conditional event probabilities agree with the real finite MH reference.
Uniform ranks (with the stated conditional independence) are inputs; this is
not a PRNG proof. The reference can require large integers.

## Multistage finite SMC

For a nonempty population and deterministic finite sequence of positive
integer-potential stages with integer proposal-row mutation laws, the actual
joint batch preimage counts give the product of the offspring marginals under
independent uniform rank pairs. The executable rank-driven stage and run
satisfy the trace relation. The evidence-weighted population law projects to
the unnormalized Feynman-Kac measure at each stage. The expected evidence
estimate equals the finite reference normalizer with independent normalized
initial sampling and the required fresh conditional draw law. This does not
certify the PRNG, continuous weights, extinction, adaptive temperatures,
bootstrap filtering on general spaces, or convergence as particle count grows.

## Repeated HMC, reroot certificates and optimization

The repeated quadratic HMC reference propagates enclosing positions without
feeding midpoint readouts back into its state. Successful output encloses the
same ideal draw-dependent path; the final point readout satisfies the specified
coordinate tolerance. Do not interpret refusal as rejection, or soundness on
success as unbiasedness conditional on success. General model derivatives,
actual Gaussian generation, bounded success rates and rounded-kernel
stationarity/perturbation remain open.

The finite rational reroot checker validates a sufficient root/tree selection
law for detailed balance. It does not prove that the actual dynamic NUTS builder
satisfies this law. That connection, including stopping, divergence, budget and
continuous weights, remains the important next algorithm obligation.

Exact rational diagonal-quadratic descent has a finite-run coordinate
contraction and objective-gap bound under the stated step/curvature bounds.
The accuracy checker certifies the given tolerance; this is not general
L-BFGS or trust-region convergence.

## Pure execution and tape contracts

A validated schedule checks its inverse on the finite index set. Fallible masked
batches preserve a supplied per-lane numerical relation to the serial result
and do not silently substitute a rejected transition for a failed computation.
Cache lookup validates both key and exact input; invalidated entries cannot be
read. Payload soundness requires an independently certified oracle relation.
These are pure executable Lean models, not proofs of native concurrent memory,
actual AxiomAD operations, ownership, or GPU side effects.

## First native L4 candidate (not L4 yet)

`AxiomInfer.Numerics.checked_sub64_exact` establishes that the implemented Lean
word-only checked subtraction agrees with exact integer subtraction followed
by representability checking for every signed 64-bit input pair, including
both overflow directions. `checked_sub64_total_iff` characterizes success.
This is the recommended small first native refinement target, independent of
continuous RNG and AxiomAD. To claim L4:

1. Pin an actual native implementation and source/IR extraction revision.
2. Prove the actual extracted operation and result representation refine the
   Lean contract for all i64 pairs, not just test cases or a matching formula.
3. Bind the proof to source/IR, dependency, compiler, flags and target hashes;
   state all trusted compiler/runtime/hardware assumptions explicitly.
4. Check panic/overflow and representation semantics, audit the native theorem
   axioms and run boundary/regression cases on the actual compiled targets.
5. Invalidate evidence whenever a linked source, toolchain or assumption changes.

No native compiler or source correspondence is certified by this round. A
Lean Int64 theorem, independent Python tests, or a source fingerprint alone
cannot establish L4. Keep sampler implementations Lean-first.

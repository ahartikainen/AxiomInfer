# Round 69: automatic initialization of a stable RMHMC policy

Round 68's user-supplied policy audit is retained. The validator checks the
registry, module and smoke source hashes, the theorem axiom reports, the
pinned toolchain, and the complete nested provider evidence chain. A retained
receipt is an evidence consistency check, not a new kernel run or signed
attestation. The historical source context and 277 exploratory proof records
are unchanged.

## Fixed-domain initialization

The new opt-in `AxiomInferStableProvider` extension separates mathematical
policy selection from numerical refinement. `automaticUniformPlans` evaluates
both implicit maps and their Jacobians on entire candidate boxes. It computes
contraction bounds automatically, requires strict image inclusion (not merely
closed-box inclusion), and uses the entire selected kick region as the input
momentum enclosure for the drift plan. `searchAutomaticUniformPlans` tries a
finite ordered list and accepts the first successful pair. Missing evaluations,
noncontractive maps and insufficient interior margins are unresolved.

`initializeRMPolicy` stores the step size, fixed admission box and both certified
root plans before any sampling. The uniform certificate establishes existence,
strict interior, uniqueness and derivative contraction on the selected regions.
The admitted set is the rectangular phase domain, not the set of individual
numerical searches that finish. The runtime classifier distinguishes definite
admission, definite exclusion and boundary ambiguity.

`rmUniformPolicyTransition` uses the selected policy in the existing partial
Metropolis transition. It can change arithmetic precision or root-search
budgets without changing the branch. For every successful initialization,
there is one exact stable branch to which every successfully resolved numerical
transition with a valid model-bound provider conforms. The existing guarded
invariance theorem applies to that exact phase kernel. Initialize once before
sampling, not at each transition. A user-constructed record with arbitrary
fields does not carry the success hypothesis of the initialization theorem.

## Derivative blocks

The smooth-energy construction obtains force and velocity derivatives as
coordinate components of the second Frechet derivative of the same scalar
Hamiltonian. Strict differentiability follows from C2 regularity; the diagonal
symmetries and mixed adjoint identity follow from symmetry of the second
derivative. The SoftAbs coordinate-derivative theorems identify the actual
provider force and velocity with the energy's first derivative. This removes
an independently supplied block certificate when the Hamiltonian is C2.
The model must still establish that regularity and full metric differentiability,
and its numerical enclosure evaluator must satisfy its provider contract.

## Limits

The finite initialization search may fail even when a valid branch exists.
The results do not prove that a bounded admission region is practically large,
that the sampler is ergodic, that all numerical transitions terminate, or that
unresolved draws can be discarded/replaced. The joint phase kernel is not yet a
verified end-to-end position refresh kernel. AxiomAD native binding, implementation
correspondence and native L4 remain open. No old scope is promoted.

## Audit

Run **AxiomInfer RMHMC stable policy audit**. No inputs are required. The audit
rebuilds the prior policy dependencies, checks the new modules with warnings
as errors, audits all new theorems, and runs standalone and model-bound smoke
checks. It uploads one diagnostic ZIP even when a check fails.

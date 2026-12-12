# Round 68: fixed-policy RMHMC transition refinement

Round 67 is retained as a successful user-supplied Actions audit. The original
registry, proof context and 277 exploratory proof records are not modified.
The receipt independently checks source and log hashes, all 12 axiom reports,
and the nested root, metric and HMC audits against the pinned checkout.

## Reference contract

`AxiomInferPolicyProvider` is a separate opt-in library. The earlier automatic
root search may find different enclosing boxes at different numerical
budgets. The mathematical proposal must *not* change with the budget.

* A `StableBranch` fixes the admissible set, the exact half momentum and
  position roots, their uniqueness regions, and the local Hamiltonian
  derivative and contraction conditions. A successful numerical root pair
  contained in these regions equals the selected roots exactly.
* `policyBoxStep` admits a numerical result only when the forward input is
  classified inside, the forward half momentum and position are enclosed in
  the fixed regions, the flipped output is classified inside, and the
  negated half momentum and old position fit the same fixed regions. The
  existing `stable_step_round_trip` theorem proves the inverse on that
  branch. Re-solving at negative step size is unnecessary for this stronger
  fixed-policy check; local inverse witnesses alone would not prove it.
* `policyBoxRun` uses the same policy for each of a fixed number of steps.
  The result encloses the ideal trajectory and the proof establishes that
  all reverse pre-step states are admitted and reverse composition returns
  the flipped initial state. `policyBoxProbe` then encloses the guarded
  proposal (including the final momentum flip).
* Initial mathematical exclusion of a nonempty trajectory gives
  `some none`. Outer `none` is unresolved (including a failed solver,
  unclassified domain, insufficient region inclusion, missing energy or
  undecidable acceptance). A zero-length trajectory proposes a momentum flip.
  This conservative implementation does not classify later failures as
  exclusions; the earlier fixed-plan exclusion machinery is separate.
* `rmPolicyStepOracle` and `rmPolicyEnergy` bind numerical evaluations to the
  same SoftAbs model provider. `rmPolicyTransition` uses the partial energy
  acceptance routine with the original log-uniform draw. Every successful
  numerical result refines `guardedReference` for the supplied fixed branch.
* `rmPolicyKernel` is the exact phase kernel for that model and branch. Its
  volume and invariance proof uses `stable_guarded_invariant`; the exact
  uniform law is `guarded_uniform_phase_law` specialized to the same energy.

## What is not established

The mathematical policy and its derivative hypotheses are supplied as a
`StableBranch` certificate; this round does not construct one for an
arbitrary SoftAbs model or show that the supplied domain oracle is valid
without a proof. The theorem assumes a valid model-bound provider, metric
regularity and a sound domain oracle, and the kernel requires measurable
energy. This is partial correctness: it is not a proof of almost-sure
numerical termination, an unconditional law for a capped solver that returns
failure, a full position-marginal refresh law, or a certified native
implementation. The exact guarded phase law must not be used to claim that
discarding numerical failures or drawing fresh randomness preserves it.
Native AxiomAD binding and source/IR correspondence remain open. No L4 gate
or prior proof-bank evidence is promoted or invalidated.

## Audit

Run **AxiomInfer RMHMC policy audit**, with no inputs. It rechecks the nested
provider chain, builds the guarded reference dependencies, compiles the new
modules strictly, prints the axioms of every theorem, and executes the
rational smoke checks. The workflow uploads one diagnostic ZIP even on a
failure. The registry status is authored, not remotely verified.

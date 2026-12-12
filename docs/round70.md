# Round 70: model-bound RMHMC position law

The Round 69 stable-provider audit is retained with the original archive and a checked receipt. The new provider modules are additive, leaving the historical proof-bank context unchanged.

The proposed position-law path uses the symmetric positive square root of the same model-bound SoftAbs metric as the trajectory. The reference Gaussian law is formulated without requiring a measurable choice of eigenvectors. The capped source uses a fixed Gaussian retry cap; genuine Gaussian exhaustion contributes a state-independent hold probability. Unresolved numerical refresh, trajectory or acceptance arithmetic instead returns `none` and is not an output sample.

Precision search retries only enclosures and numerical settings, keeping the mathematical policy, exact state, Gaussian tape and acceptance draw fixed. The generic search theorems establish selection, finite-prefix success, soundness and almost-everywhere success conditional on eventual successful attempts. They do not prove that the concrete numerical oracles eventually resolve every required predicate. The numerical result, when successful, is an enclosure of the reference position, not a proof of an exact floating-point sample.

Local validation: five generic precision-search theorems compiled under strict warnings, all five axiom reports contain only standard Lean axioms, seven search guards passed, seven new Python regression tests passed, and the nine pinned dependency revisions matched. The remaining 25 model-specific theorem candidates and 14 smoke guards are staged for the dedicated **AxiomInfer RMHMC position law audit**. The serial local dependency build did not finish, and the full Python suite was not rerun. No native L4 claims are added.

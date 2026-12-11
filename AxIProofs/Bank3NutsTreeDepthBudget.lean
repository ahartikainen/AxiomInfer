import AxiomInfer.MCMC.NUTS.Weights
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_nuts_tree_depth_budget (depth : Nat) : (∑ i ∈ Finset.range (depth+1), AxiomInfer.NUTS.treeCapacity i)+1 = 2^(depth+1) := by
  induction depth with
  | zero => simp [AxiomInfer.NUTS.treeCapacity]
  | succ n ih =>
    rw [Finset.sum_range_succ, AxiomInfer.NUTS.treeCapacity, pow_succ]
    omega

end AxiomInfer.Bank3

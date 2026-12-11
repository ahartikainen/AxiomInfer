import AxiomInfer.MCMC.NUTS.Weights
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank2_nuts_bounded_stack_nodes (depth : Nat) : (2*treeCapacity depth-1)+1 = 2*treeCapacity depth := by
  have h := capacity_positive depth
  omega

end AxiomInfer.NUTS

import AxiomInfer.MCMC.NUTS.TreeBuilder
import AxiomInfer.MCMC.NUTS.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank_nuts_tree_count_capacity {T : Type*} (step : T → T) (depth : Nat) (s : T) : (buildTree step depth s).flatten.length = treeCapacity depth := by
  simp [treeCapacity,build_tree_flatten,orbit_length]

end AxiomInfer.NUTS

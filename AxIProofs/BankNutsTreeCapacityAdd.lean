import AxiomInfer.MCMC.NUTS.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank_nuts_tree_capacity_add (a b : Nat) : treeCapacity (a+b) = treeCapacity a * treeCapacity b := by
  simp [treeCapacity,pow_add]

end AxiomInfer.NUTS

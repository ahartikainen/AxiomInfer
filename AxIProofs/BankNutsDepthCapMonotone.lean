import AxiomInfer.MCMC.NUTS.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank_nuts_depth_cap_monotone (a b : Nat) (h : a ≤ b) : treeCapacity a ≤ treeCapacity b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold treeCapacity
  rw [pow_add]
  exact Nat.le_mul_of_pos_right _ (by positivity)

end AxiomInfer.NUTS

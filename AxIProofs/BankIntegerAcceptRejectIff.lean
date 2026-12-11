import AxiomInfer.MCMC.IntegerMetropolis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank_integer_accept_reject_iff (a b r : Nat) : integerAccept a b r = some false ↔ r < acceptCapacity a ∧ min a b ≤ r := by
  unfold integerAccept
  by_cases h : r < acceptCapacity a
  · simp [h]; omega
  · simp [h]

end AxiomInfer.Finite

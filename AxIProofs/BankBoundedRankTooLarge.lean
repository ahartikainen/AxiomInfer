import AxiomInfer.Execution.BoundedRandom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_bounded_rank_too_large (capacity bound word : Nat) (h : capacity < bound) : boundedRank capacity bound word = none := by
  rw [bounded_rank_none, Nat.div_eq_of_lt h]
  simp

end AxiomInfer.Execution

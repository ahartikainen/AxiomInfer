import AxiomInfer.Execution.BoundedRandom
import AxIProofs.BankBoundedRankExactIff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_bounded_rank_full_word (capacity word : Nat) (hw : word < capacity) : boundedRank capacity capacity word = some word := by
  have hp : 0 < capacity := by omega
  apply (bank_bounded_rank_exact_iff _ _ _ _).mpr
  simp [hp, hw, Nat.mod_eq_of_lt hw]

end AxiomInfer.Execution

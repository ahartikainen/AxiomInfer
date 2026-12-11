import AxiomInfer.Execution.BoundedRandom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_bounded_rank_exact_iff (capacity bound word r : Nat) : boundedRank capacity bound word = some r ↔
    0 < bound ∧ word < capacity / bound * bound ∧ r = word % bound := by
  constructor
  · intro h
    exact ⟨(bounded_rank_success _ _ _ _ h).1, (bounded_rank_success _ _ _ _ h).2.1, (bounded_rank_success _ _ _ _ h).2.2.1⟩
  · rintro ⟨hb, hw, rfl⟩
    simp [boundedRank, hb, hw]

end AxiomInfer.Execution

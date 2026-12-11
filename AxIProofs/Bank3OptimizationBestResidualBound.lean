import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_optimization_best_residual_bound (n : Nat) (a : Fin n → ℝ) (C δ : ℝ) (h : ∑ i, a i ≤ C) (hb : C < (n : ℝ)*δ) : ∃ i, a i < δ := by
  by_contra! hno
  have hsum : (∑ _i : Fin n, δ) ≤ ∑ i, a i := Finset.sum_le_sum (fun i _ => hno i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  linarith

end AxiomInfer.Bank3

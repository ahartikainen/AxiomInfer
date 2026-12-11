import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_geometric_error_floor (ρ δ : ℝ) (e : Nat → ℝ) (hr : 0 ≤ ρ) (hr1 : ρ < 1) (hd : 0 ≤ δ)
    (h : ∀ n, e (n+1) ≤ ρ*e n+δ) (n : Nat) : e n ≤ ρ^n*e 0+δ/(1-ρ) := by
  have hb : 0 < 1-ρ := by linarith
  have hf : ρ*(δ/(1-ρ))+δ = δ/(1-ρ) := by field_simp [ne_of_gt hb]; ring
  induction n with
  | zero => simp only [pow_zero, one_mul]; linarith [div_nonneg hd hb.le]
  | succ n ih =>
    calc
      e (n+1) ≤ ρ*e n+δ := h n
      _ ≤ ρ*(ρ^n*e 0+δ/(1-ρ))+δ := add_le_add_left (mul_le_mul_of_nonneg_left ih hr) _
      _ = _ := by rw [pow_succ, mul_add, add_assoc, hf]; ring

end AxiomInfer.Bank3

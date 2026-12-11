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



theorem bank3_finite_observable_error {X : Type*} [Fintype X] (p q f : X → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C) :
    |(∑ x, p x*f x)-(∑ x, q x*f x)| ≤ C*(∑ x, |p x-q x|) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |p x*f x-q x*f x| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, C*|p x-q x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end AxiomInfer.Bank3

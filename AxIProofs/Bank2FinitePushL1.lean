import AxiomInfer.Probability.FiniteKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank2_finite_push_l1 {X : Type*} [Fintype X] (K : Kernel X) (v : X → ℝ) :
  (∑ y, |∑ x, v x * K.mass x y|) ≤ ∑ x, |v x| := by
  calc
    (∑ y, |∑ x, v x * K.mass x y|) ≤ ∑ y, ∑ x, |v x * K.mass x y| := by
      apply Finset.sum_le_sum
      intro y _
      exact Finset.abs_sum_le_sum_abs ..
    _ = ∑ x, ∑ y, |v x| * K.mass x y := by
      simp_rw [abs_mul, abs_of_nonneg (K.nonneg _ _)]
      rw [Finset.sum_comm]
    _ = ∑ x, |v x| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, K.row_sum, mul_one]

end AxiomInfer.Finite

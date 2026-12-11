import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Probability.FiniteKernel
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_finite_row_perturbation {X : Type*} [Fintype X] (K L : AxiomInfer.Finite.Kernel X) (p : X → ℝ) (ε : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1)
    (he : ∀ x, (∑ y, |K.mass x y-L.mass x y|) ≤ ε) :
    (∑ y, |(∑ x, p x*K.mass x y)-(∑ x, p x*L.mass x y)|) ≤ ε := by
  calc
    _ = ∑ y, |∑ x, p x*(K.mass x y-L.mass x y)| := by
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ y, ∑ x, |p x*(K.mass x y-L.mass x y)| := Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs ..)
    _ = ∑ x, p x*(∑ y, |K.mass x y-L.mass x y|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_mul, abs_of_nonneg (hp x)]
    _ ≤ ∑ x, p x*ε := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (he x) (hp x))
    _ = ε := by rw [← Finset.sum_mul, hm, one_mul]

end AxiomInfer.Bank3

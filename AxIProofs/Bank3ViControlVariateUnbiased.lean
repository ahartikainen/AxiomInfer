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



theorem bank3_vi_control_variate_unbiased {n : Nat} (w g h : Fin n → ℝ) (m β : ℝ)
    (hw : ∑ i, w i = 1) (hm : ∑ i, w i*h i = m) :
    (∑ i, w i*(g i-β*(h i-m))) = ∑ i, w i*g i := by
  calc
    _ = ∑ i, (w i*g i-β*(w i*h i-m*w i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,hm,hw]; ring

end AxiomInfer.Bank3

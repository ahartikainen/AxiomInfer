import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank2_armijo_with_gradient_error (old new step c approxSlope trueSlope err : ℝ) (hs : 0 < step) (hc : 0 < c)
    (he : |approxSlope-trueSlope| ≤ err) (hd : approxSlope+err < 0)
    (h : new ≤ old+c*step*(approxSlope-err)) : new < old ∧ new ≤ old+c*step*trueSlope := by
  have hl : approxSlope-err ≤ trueSlope := by linarith [(abs_le.mp he).2]
  have ht : trueSlope < 0 := by linarith [(abs_le.mp he).1]
  have hprod := mul_le_mul_of_nonneg_left hl (mul_nonneg hc.le hs.le)
  have hb : new ≤ old+c*step*trueSlope := by linarith
  exact ⟨lt_of_le_of_lt hb (by have := mul_neg_of_pos_of_neg (mul_pos hc hs) ht; linarith),hb⟩

end AxiomInfer.Optimization

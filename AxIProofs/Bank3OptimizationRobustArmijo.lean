import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Optimization.Descent
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_optimization_robust_armijo (f0 f1 v0 v1 e0 e1 c step slope : ℝ) (he0 : |v0-f0| ≤ e0) (he1 : |v1-f1| ≤ e1)
    (hc : 0 < c) (hs : 0 < step) (hd : slope < 0)
    (h : v1+e1 ≤ v0-e0+c*step*slope) : f1 < f0 := by
  have hh : f1 ≤ f0+c*step*slope := by
    have ha := (abs_le.mp he0).2
    have hb := (abs_le.mp he1).1
    linarith
  exact AxiomInfer.Optimization.armijo_strict_descent hs hc hd hh

end AxiomInfer.Bank3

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
namespace AxiomInfer.Numerics



theorem bank2_decision_reject_margin (u truth uHat truthHat eu et : ℝ) (hu : |uHat-u| ≤ eu) (ht : |truthHat-truth| ≤ et)
    (h : truthHat+et < uHat-eu) : truth < u := by
  linarith [(abs_le.mp hu).2,(abs_le.mp ht).1]

end AxiomInfer.Numerics

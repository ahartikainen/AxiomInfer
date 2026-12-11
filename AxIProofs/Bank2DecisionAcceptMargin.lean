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



theorem bank2_decision_accept_margin (u truth uHat truthHat eu et : ℝ) (hu : |uHat-u| ≤ eu) (ht : |truthHat-truth| ≤ et)
    (h : uHat+eu ≤ truthHat-et) : u ≤ truth := by
  linarith [(abs_le.mp hu).1,(abs_le.mp ht).2]

end AxiomInfer.Numerics

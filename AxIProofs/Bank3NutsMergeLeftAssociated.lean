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



theorem bank3_nuts_merge_left_associated (a b c item : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((a+b)/(a+b+c))*(a/(a+b))*(item/a) = item/(a+b+c) := by
  have hab : 0 < a+b := by linarith
  have ht : 0 < a+b+c := by linarith
  field_simp [ne_of_gt ha, ne_of_gt hab, ne_of_gt ht]

end AxiomInfer.Bank3

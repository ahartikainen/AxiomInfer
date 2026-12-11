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
namespace AxiomInfer.HMC



theorem bank2_adaptation_dual_average_convex (old next w lo hi : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ho : lo ≤ old ∧ old ≤ hi) (hn : lo ≤ next ∧ next ≤ hi) :
    lo ≤ w*next+(1-w)*old ∧ w*next+(1-w)*old ≤ hi := by
  have h0 := sub_nonneg.mpr hw1
  constructor
  · nlinarith [mul_nonneg hw (sub_nonneg.mpr hn.1), mul_nonneg h0 (sub_nonneg.mpr ho.1)]
  · nlinarith [mul_nonneg hw (sub_nonneg.mpr hn.2), mul_nonneg h0 (sub_nonneg.mpr ho.2)]

end AxiomInfer.HMC

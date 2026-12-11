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



theorem bank3_optimization_inexact_descent (old new step normSq δ L : ℝ) (hs : 0 < step) (hn : 0 < normSq) (hl : L*step ≤ 1)
    (he : δ < normSq/2)
    (hb : new ≤ old-step*(normSq-δ)+L*step^2*normSq/2) : new < old := by
  have h1 : 0 < step*(normSq/2-δ) := mul_pos hs (by linarith)
  have h2 : (L*step)*(step*normSq) ≤ 1*(step*normSq) := mul_le_mul_of_nonneg_right hl (mul_nonneg hs.le hn.le)
  nlinarith

end AxiomInfer.Bank3

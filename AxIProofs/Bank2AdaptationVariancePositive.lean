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



theorem bank2_adaptation_variance_positive {n : Nat} (samples : Fin n → ℝ) (center ridge : ℝ) (h : 0 < ridge) :
    0 < ridge+(∑ i, (samples i-center)^2)/(n:ℝ) := by
  have hn : 0 ≤ (∑ i, (samples i-center)^2)/(n:ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (by positivity)
  linarith

end AxiomInfer.HMC

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxIProofs.AadErrorFiniteSum
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_optimization_certified_curvature {n : Nat} (s y yHat e : Fin n → ℝ) (he : ∀ i, |yHat i-y i| ≤ e i)
    (h : ∑ i, e i*|s i| < ∑ i, s i*yHat i) : 0 < ∑ i, s i*y i := by
  have herr : |(∑ i, s i*yHat i)-(∑ i, s i*y i)| ≤ ∑ i, e i*|s i| := by
    apply AxiomADBatch.L4Wave1.error_finite_sum
    intro i
    rw [← mul_sub, abs_mul, mul_comm (e i)]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  linarith [(abs_le.mp herr).2]

end AxiomInfer.Bank3

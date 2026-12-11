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
namespace AxiomInfer.SMC



theorem bank2_smc_ess_square_lower {n : Nat} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : (∑ i, w i^2) ≤ (∑ i, w i)^2 := by
  calc
    (∑ i, w i^2) ≤ ∑ i, w i*(∑ j, w j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)) (hw i)
    _ = (∑ i, w i)^2 := by rw [← Finset.sum_mul, pow_two]

end AxiomInfer.SMC

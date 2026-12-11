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



theorem bank3_rmhmc_force_directional_error {n : Nat} (A B : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (e : Fin n → Fin n → ℝ)
    (h : ∀ i j, |B i j-A i j| ≤ e i j) (i : Fin n) :
    |(∑ j, B i j*v j)-(∑ j, A i j*v j)| ≤ ∑ j, e i j*|v j| := by
  apply AxiomADBatch.L4Wave1.error_finite_sum
  intro j
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

end AxiomInfer.Bank3

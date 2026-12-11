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



theorem bank3_vi_batch_mean_error {n : Nat} (a x e : Fin n → ℝ) (hn : 0 < n) (h : ∀ i, |a i-x i| ≤ e i) :
    |(∑ i, a i)/(n : ℝ)-(∑ i, x i)/(n : ℝ)| ≤ (∑ i, e i)/(n : ℝ) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← sub_div,abs_div,abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (AxiomADBatch.L4Wave1.error_finite_sum a x e h) hpos.le

end AxiomInfer.Bank3

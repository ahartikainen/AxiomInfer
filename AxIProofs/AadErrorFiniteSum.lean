import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! 152-rounded-contraction-error: error-finite-sum. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open scoped BigOperators

theorem error_finite_sum {n : ℕ} (a x e : Fin n → ℝ) (h : ∀ i, |a i-x i| ≤ e i) :
 |(∑ i, a i)-(∑ i, x i)| ≤ ∑ i, e i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i))

end AxiomADBatch.L4Wave1

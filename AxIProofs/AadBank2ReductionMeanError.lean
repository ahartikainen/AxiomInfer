import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Mean of a finite nonempty vector with uniform absolute error; supporting proof, not native L4 certification. -/
namespace AxiomADBatch.L4Bank2
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators


theorem reduction_mean_error {n : Nat} (hn : 0 < n) (x y : Fin n → ℝ) (e : ℝ) (h : ∀ i, |x i-y i| ≤ e) : |(∑ i, x i)/(n:ℝ)-(∑ i, y i)/(n:ℝ)| ≤ e := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hnR]
  apply (div_le_iff₀ hnR).2
  calc
    _ ≤ ∑ i : Fin n, |x i-y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, e := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [mul_comm]

end AxiomADBatch.L4Bank2

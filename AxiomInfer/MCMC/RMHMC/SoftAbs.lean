import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.RMHMC

/-- Exact real specification of lambda*coth(alpha*lambda), with the
continuous-extension value at zero. NOT the numerical evaluation formula:
exponential overflow and cancellation require a different implementation. -/
noncomputable def softAbs (alpha eigenvalue : ℝ) : ℝ :=
  if eigenvalue = 0 then 1 / alpha else
    eigenvalue * (Real.exp (2*alpha*eigenvalue) + 1) /
      (Real.exp (2*alpha*eigenvalue) - 1)

theorem softAbs_zero (alpha : ℝ) : softAbs alpha 0 = 1 / alpha := by
  simp [softAbs]

theorem softAbs_positive {alpha : ℝ} (ha : 0 < alpha) (eigenvalue : ℝ) :
    0 < softAbs alpha eigenvalue := by
  by_cases hz : eigenvalue = 0
  · rw [hz, softAbs_zero]
    exact div_pos (by norm_num) ha
  · rw [softAbs, if_neg hz]
    have hepos : 0 < Real.exp (2*alpha*eigenvalue) + 1 := by positivity
    rcases lt_or_gt_of_ne hz with hn | hp
    · have harg : 2*alpha*eigenvalue < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hn
      have he : Real.exp (2*alpha*eigenvalue) < 1 := Real.exp_lt_one_iff.mpr harg
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hn hepos) (sub_neg.mpr he)
    · have harg : 0 < 2*alpha*eigenvalue := by positivity
      have he : 1 < Real.exp (2*alpha*eigenvalue) := Real.one_lt_exp_iff.mpr harg
      exact div_pos (mul_pos hp hepos) (sub_pos.mpr he)

/-- The diagonal quadratic form is positive on any vector with at least one
nonzero component. Extending through an orthogonal eigendecomposition
is a separate matrix theorem. -/
theorem softAbs_diagonal_positive {d : Nat} {alpha : ℝ} (ha : 0 < alpha)
    (eigenvalues x : Fin d → ℝ) (i : Fin d) (hi : x i ≠ 0) :
    0 < ∑ j, softAbs alpha (eigenvalues j) * (x j)^2 := by
  have hnon : ∀ j : Fin d, 0 ≤ softAbs alpha (eigenvalues j) * (x j)^2 :=
    fun j => mul_nonneg (le_of_lt (softAbs_positive ha _)) (sq_nonneg _)
  have hpos : 0 < softAbs alpha (eigenvalues i) * (x i)^2 :=
    mul_pos (softAbs_positive ha _) (sq_pos_of_ne_zero hi)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i))

end AxiomInfer.RMHMC

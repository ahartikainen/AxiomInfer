import AxiomInfer.MCMC.RMHMC.SoftAbsDerivative
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit false
namespace AxiomInfer.RMHMC

/-- The divided exponential difference is analytic through zero. Using
its derivative at zero avoids any singular division in the specification. -/
noncomputable def expDivDiff (alpha : ℝ) : ℝ → ℝ :=
  dslope (fun x : ℝ => Real.exp (2*alpha*x)) 0

theorem exp_divdiff_zero (alpha : ℝ) : expDivDiff alpha 0 = 2*alpha := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (2*alpha*x)) (2*alpha) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (2*alpha*0)).comp (0 : ℝ) (hasDerivAt_const_mul (2*alpha))
  rw [expDivDiff, dslope_same, h.deriv]

theorem exp_divdiff_nonzero (alpha x : ℝ) (hx : x ≠ 0) :
    expDivDiff alpha x = (Real.exp (2*alpha*x)-1)/x := by
  rw [expDivDiff, dslope_of_ne _ hx]
  simp [slope_def_field]

theorem exp_divdiff_ne (alpha x : ℝ) (ha : 0 < alpha) : expDivDiff alpha x ≠ 0 := by
  by_cases hx : x = 0
  · rw [hx, exp_divdiff_zero]; positivity
  · rw [exp_divdiff_nonzero alpha x hx]
    exact div_ne_zero (softAbs_denominator_ne ha hx) hx

theorem softAbs_divdiff (alpha : ℝ) (ha : 0 < alpha) (x : ℝ) :
    softAbs alpha x = (Real.exp (2*alpha*x)+1)/expDivDiff alpha x := by
  by_cases hx : x = 0
  · subst x
    rw [softAbs_zero, exp_divdiff_zero]
    simp
    field_simp <;> ring
  · rw [softAbs, if_neg hx, exp_divdiff_nonzero alpha x hx]
    field_simp [hx, softAbs_denominator_ne ha hx]
    <;> ring

/-- Global real analyticity, including the removable singularity at zero. -/
theorem softAbs_analytic (alpha : ℝ) (ha : 0 < alpha) (x : ℝ) : AnalyticAt ℝ (softAbs alpha) x := by
  have he : AnalyticAt ℝ (fun t : ℝ => Real.exp (2*alpha*t)) x :=
    (analyticAt_rexp (x := 2*alpha*x)).comp (analyticAt_const.mul analyticAt_id)
  have hd : AnalyticAt ℝ (expDivDiff alpha) x := he.dslope 0
  have h : AnalyticAt ℝ (fun t => (Real.exp (2*alpha*t)+1)/expDivDiff alpha t) x :=
    (he.add analyticAt_const).div hd (exp_divdiff_ne alpha x ha)
  rw [show softAbs alpha = (fun t => (Real.exp (2*alpha*t)+1)/expDivDiff alpha t) from funext (softAbs_divdiff alpha ha)]
  exact h

theorem softAbs_differentiable (alpha : ℝ) (ha : 0 < alpha) : Differentiable ℝ (softAbs alpha) :=
  fun x => (softAbs_analytic alpha ha x).differentiableAt

/-- The derivative of the even analytic extension at zero is exactly zero. -/
theorem softAbs_deriv_zero (alpha : ℝ) (ha : 0 < alpha) : HasDerivAt (softAbs alpha) 0 0 := by
  have h := (softAbs_differentiable alpha ha 0).hasDerivAt
  have hn := h.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
  have he : (fun x : ℝ => softAbs alpha (-x)) = softAbs alpha := funext (softAbs_even ha)
  have hn' : HasDerivAt (softAbs alpha) (-(deriv (softAbs alpha) 0)) 0 := by
    simpa [Function.comp_def, he] using hn
  have hz := h.unique hn'
  have hh : deriv (softAbs alpha) 0 = 0 := by linarith
  simpa [hh] using h

end AxiomInfer.RMHMC

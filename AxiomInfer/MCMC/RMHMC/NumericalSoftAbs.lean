import AxiomInfer.Numerics.ExpInterval
import AxiomInfer.MCMC.RMHMC.Spectral

set_option autoImplicit false

namespace AxiomInfer.RMHMC

open AxiomInfer.Numerics

/-- Stable equivalent of SoftAbs for a positive argument. Only the
exponential of a nonpositive argument needs to be evaluated. -/
theorem softAbs_stable_positive {alpha x : ℝ} (ha : 0 < alpha) (hx : 0 < x) :
    softAbs alpha x = x*(1+Real.exp (-(2*alpha*x)))/(1-Real.exp (-(2*alpha*x))) := by
  have ht : 0 < 2*alpha*x := by positivity
  have hE : 1 < Real.exp (2*alpha*x) := Real.one_lt_exp_iff.mpr ht
  have hN : Real.exp (2*alpha*x) ≠ 0 := Real.exp_ne_zero _
  have hD : Real.exp (2*alpha*x)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hE)
  have hneg : Real.exp (-(2*alpha*x)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hD' : 1-Real.exp (-(2*alpha*x)) ≠ 0 := ne_of_gt (sub_pos.mpr hneg)
  rw [softAbs, if_neg hx.ne', Real.exp_neg] at *
  field_simp [hN,hD,hD']
  <;> ring

theorem softAbs_abs {alpha : ℝ} (ha : 0 < alpha) (x : ℝ) :
    softAbs alpha |x| = softAbs alpha x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), softAbs_even ha]

/-- Exact rational input, explicit Taylor and range-reduction budgets.
Zero has a separate exact formula. Near-zero cancellation can make the
interval denominator touch zero; that case returns none for refinement. -/
def softAbsEnclose (alpha x : ℚ) (terms parts : Nat) : Option RatInterval :=
  if 0 < alpha then
    if x = 0 then some (RatInterval.point (1/alpha))
    else do
      let e ← expEnclose (-(2*alpha*|x|)) terms parts
      let numerator := (RatInterval.point |x|).mul ((RatInterval.point 1).add e)
      numerator.divPositive ((RatInterval.point 1).sub e)
  else none

theorem softAbs_enclose_sound (alpha x : ℚ) (terms parts : Nat) (a : RatInterval)
    (h : softAbsEnclose alpha x terms parts = some a) : Contains a.real (softAbs (alpha : ℝ) (x : ℝ)) := by
  unfold softAbsEnclose at h
  split at h
  next ha =>
    have ha' : (0 : ℝ) < alpha := by exact_mod_cast ha
    split at h
    next hx =>
      rw [← Option.some.inj h, hx]
      simpa [softAbs_zero] using rat_point_sound (1/alpha)
    next hx =>
      cases he : expEnclose (-(2*alpha*|x|)) terms parts with
      | none => simp [he] at h
      | some e =>
        simp only [he, Option.bind_some] at h
        have he' := exp_enclose_sound _ terms parts e he
        push_cast at he'
        have h1 := rat_point_sound 1
        have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
        have hpos : 0 < |(x : ℝ)| := abs_pos.mpr hx'
        have hm := rat_point_sound |x|
        push_cast at hm
        have hnum := rat_mul_sound _ _ _ _ hm (rat_add_sound _ _ _ _ h1 he')
        have hden := rat_sub_sound _ _ _ _ h1 he'
        have hr := rat_div_positive_sound _ _ _ _ _ hnum hden h
        push_cast at hr
        rw [← softAbs_stable_positive ha' hpos, softAbs_abs ha'] at hr
        exact hr
  next => contradiction

end AxiomInfer.RMHMC

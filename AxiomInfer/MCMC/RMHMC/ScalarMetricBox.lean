import AxiomInfer.MCMC.RMHMC.NumericalSoftAbs
import AxiomInfer.MCMC.RMHMC.SoftAbsSmooth
import AxiomInfer.Numerics.ExpBox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics

/-- The nonpositive-exponential form of the slope, evaluated without
an overflowing positive exponential. -/
theorem softabs_stable_slope (alpha x : ℝ) (ha : 0 < alpha) (hx : 0 < x) :
    deriv (softAbs alpha) x = (1 + Real.exp (-(2*alpha*x))) / (1 - Real.exp (-(2*alpha*x))) -
      4*alpha*x*Real.exp (-(2*alpha*x))/(1-Real.exp (-(2*alpha*x)))^2 := by
  have hn : Real.exp (2*alpha*x) ≠ 0 := Real.exp_ne_zero _
  have hd : Real.exp (2*alpha*x)-1 ≠ 0 := softAbs_denominator_ne ha hx.ne'
  have he : 1-Real.exp (-(2*alpha*x)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))).ne'
  rw [softAbs_deriv_nonzero ha hx.ne', softAbsSlope, Real.exp_neg] at *
  generalize Real.exp (2*alpha*x) = t at *
  field_simp [hn, hd, he] <;> ring

structure ScalarMetricBox where
  mass : RatInterval
  slope : RatInterval
  deriving Repr

/-- Strictly positive interval branch. Failed denominator certification
is unresolved, not a division by zero or a substitute metric. -/
def positiveScalarMetricBox (alpha : ℚ) (terms parts : Nat) (a : RatInterval) : Option ScalarMetricBox := do
  if 0 < alpha ∧ 0 < a.lo then
    let b ← expBox ((RatInterval.point (-(2*alpha))).mul a) terms parts
    let den := (RatInterval.point 1).sub b
    let ratio ← ((RatInterval.point 1).add b).divPositive den
    let slopeCorrection ← (((RatInterval.point (4*alpha)).mul a).mul b).divPositive (den.mul den)
    let mass := a.mul ratio
    if 0 < mass.lo then some ⟨mass, ratio.sub slopeCorrection⟩ else none
  else none

theorem positive_scalar_metric_box_sound (alpha : ℚ) (terms parts : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x) (o : ScalarMetricBox)
    (ho : positiveScalarMetricBox alpha terms parts a = some o) :
    Contains o.mass.real (softAbs (alpha : ℝ) x) ∧
      Contains o.slope.real (deriv (softAbs (alpha : ℝ)) x) := by
  unfold positiveScalarMetricBox at ho
  split at ho
  next h =>
    cases hb : expBox ((RatInterval.point (-(2*alpha))).mul a) terms parts with
    | none => simp [hb] at ho
    | some b =>
      cases hr : ((RatInterval.point 1).add b).divPositive ((RatInterval.point 1).sub b) with
      | none => simp [hb,hr] at ho
      | some r =>
        cases hc : (((RatInterval.point (4*alpha)).mul a).mul b).divPositive (((RatInterval.point 1).sub b).mul ((RatInterval.point 1).sub b)) with
        | none => simp [hb,hr,hc] at ho
        | some c =>
          simp [hb,hr,hc] at ho
          rw [← ho.2]
          have ha : (0 : ℝ) < alpha := by exact_mod_cast h.1
          have hl : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast h.2
          have hxpos : 0 < x := hl.trans_le hx.1
          have harg := rat_mul_sound _ _ _ _ (rat_point_sound (-(2*alpha))) hx
          push_cast at harg
          have harg' : Contains ((RatInterval.point (-(2*alpha))).mul a).real (-(2*(alpha : ℝ)*x)) := by
            convert harg using 1 <;> ring
          have he := exp_box_sound _ b terms parts _ harg' hb
          have h1 := rat_point_sound 1
          have hn := rat_add_sound _ _ _ _ h1 he
          have hd := rat_sub_sound _ _ _ _ h1 he
          have hratio := rat_div_positive_sound _ _ _ _ _ hn hd hr
          have hmul := rat_mul_sound _ _ _ _ (rat_point_sound (4*alpha)) hx
          push_cast at hmul
          have hcorr := rat_div_positive_sound _ _ _ _ _ (rat_mul_sound _ _ _ _ hmul he)
            (rat_mul_sound _ _ _ _ hd hd) hc
          constructor
          · have hm := rat_mul_sound _ _ _ _ hx hratio
            rw [softAbs_stable_positive ha hxpos]
            convert hm using 1 <;> ring
          · have hs := rat_sub_sound _ _ _ _ hratio hcorr
            rw [softabs_stable_slope _ _ ha hxpos]
            convert hs using 1 <;> ring
  next => contradiction

/-- Reflect the strictly negative branch using evenness of SoftAbs and
oddness of its derivative. Exact zero has its analytic extension.
An interval straddling zero is deliberately unresolved in this solver. -/
def scalarMetricBox (alpha : ℚ) (terms parts : Nat) (a : RatInterval) : Option ScalarMetricBox := do
  if 0 < alpha then
    if 0 < a.lo then positiveScalarMetricBox alpha terms parts a
    else if a.hi < 0 then
      let o ← positiveScalarMetricBox alpha terms parts a.neg
      return ⟨o.mass, o.slope.neg⟩
    else if a.lo = 0 ∧ a.hi = 0 then some ⟨RatInterval.point (1/alpha), RatInterval.point 0⟩
    else none
  else none

theorem scalar_metric_reflection (alpha x : ℝ) (ha : 0 < alpha) :
    deriv (softAbs alpha) (-x) = -deriv (softAbs alpha) x := by
  have h := (softAbs_differentiable alpha ha (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)
  have he : (fun y : ℝ => softAbs alpha (-y)) = softAbs alpha := funext (softAbs_even ha)
  have h' : HasDerivAt (softAbs alpha) (-deriv (softAbs alpha) (-x)) x := by
    simpa [Function.comp_def,he] using h
  have hh := (softAbs_differentiable alpha ha x).hasDerivAt.unique h'
  linarith

theorem scalar_metric_box_sound (alpha : ℚ) (terms parts : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x) (o : ScalarMetricBox)
    (ho : scalarMetricBox alpha terms parts a = some o) :
    Contains o.mass.real (softAbs (alpha : ℝ) x) ∧
      Contains o.slope.real (deriv (softAbs (alpha : ℝ)) x) := by
  unfold scalarMetricBox at ho
  by_cases ha : 0 < alpha
  · have ha' : (0 : ℝ) < alpha := by exact_mod_cast ha
    rw [if_pos ha] at ho
    split at ho
    next hp => exact positive_scalar_metric_box_sound _ _ _ _ _ hx _ ho
    next hp =>
      split at ho
      next hn =>
        cases hb : positiveScalarMetricBox alpha terms parts a.neg with
        | none => simp [hb] at ho
        | some b =>
          simp [hb] at ho
          rw [← ho]
          obtain ⟨hm,hs⟩ := positive_scalar_metric_box_sound _ _ _ _ _ (rat_neg_sound _ _ hx) _ hb
          rw [softAbs_even ha'] at hm
          rw [scalar_metric_reflection _ _ ha'] at hs
          exact ⟨hm,by simpa using rat_neg_sound _ _ hs⟩
      next hn =>
        split at ho
        next hz =>
          rw [← Option.some.inj ho]
          have hz' : a.lo = 0 ∧ a.hi = 0 := by simpa using hz
          have hx0 : x = 0 := by
            obtain ⟨hl,hu⟩ := hx
            change (a.lo : ℝ) ≤ x at hl
            change x ≤ (a.hi : ℝ) at hu
            rw [hz'.1,Rat.cast_zero] at hl
            rw [hz'.2,Rat.cast_zero] at hu
            exact le_antisymm hu hl
          subst x
          rw [softAbs_zero,(softAbs_deriv_zero _ ha').deriv]
          exact ⟨by simpa using rat_point_sound (1/alpha),by simpa using rat_point_sound 0⟩
        next => contradiction
  · simp [ha] at ho

end AxiomInfer.RMHMC

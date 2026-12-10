import AxiomInfer.MCMC.RMHMC.ScalarMetricBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics

/-- Dimensionless divided exponential and the extension of its slope. -/
noncomputable def exprel (z : ℝ) : ℝ :=
  if z = 0 then 1 else (Real.exp z - 1) / z

noncomputable def exprelSlope (z : ℝ) : ℝ :=
  if z = 0 then 1/2 else (z * Real.exp z - Real.exp z + 1) / z^2

theorem exprel_mean_value (z : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, exprel z = Real.exp (z*t) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, by norm_num, by simp [exprel]⟩
  · have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (z*s)) (Real.exp (z*t)*z) t :=
      (Real.hasDerivAt_exp (z*t)).comp t (hasDerivAt_const_mul z)
    obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => Real.exp (z*s))
      (fun s => Real.exp (z*s)*z) (by norm_num : (0:ℝ)<1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    simp only [mul_one, mul_zero, Real.exp_zero, sub_zero, div_one] at h
    rw [exprel, if_neg hz, ← h, mul_div_cancel_right₀ _ hz]

/-- Cauchy's mean value theorem gives the second divided difference
without dividing by an interval containing zero. -/
theorem exprel_slope_mean_value (z : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, exprelSlope z = Real.exp (z*t)/2 := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, by norm_num, by simp [exprelSlope]⟩
  · let f := fun t : ℝ => z*t*Real.exp (z*t) - Real.exp (z*t) + 1
    have hd (t : ℝ) : HasDerivAt f (z^2*t*Real.exp (z*t)) t := by
      have h := (Real.hasDerivAt_exp (z*t)).comp t (hasDerivAt_const_mul z)
      have hh := (((hasDerivAt_const_mul z).mul h).sub h).add_const 1
      convert hh using 1
      · rfl
      · simp only [Function.comp_def]
        ring
    have hg (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa [pow_one, Pi.pow_apply, id_eq] using (hasDerivAt_id t).fun_pow 2
    obtain ⟨t, ht, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
      (fun t => z^2*t*Real.exp (z*t)) (by norm_num : (0:ℝ)<1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
      (fun s : ℝ => s^2) (fun s => 2*s)
      (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    simp [f] at h
    rw [exprelSlope, if_neg hz]
    have htne := ht.1.ne'
    field_simp [hz]
    apply mul_right_cancel₀ htne
    linear_combination -h

theorem exprel_positive (z : ℝ) : 0 < exprel z := by
  obtain ⟨t, _, h⟩ := exprel_mean_value z
  rw [h]
  exact Real.exp_pos _

theorem softabs_exprel_mass (alpha x : ℝ) (ha : 0 < alpha) :
    softAbs alpha x = (Real.exp (2*alpha*x)+1)/(2*alpha*exprel (2*alpha*x)) := by
  by_cases hx : x = 0
  · subst x
    simp [softAbs_zero,exprel]
    field_simp <;> ring
  · have hz : 2*alpha*x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hx
    rw [softAbs, if_neg hx, exprel, if_neg hz]
    field_simp [hx,ha.ne',softAbs_denominator_ne ha hx] <;> ring

theorem softabs_exprel_slope (alpha x : ℝ) (ha : 0 < alpha) :
    deriv (softAbs alpha) x =
      (Real.exp (2*alpha*x)*exprel (2*alpha*x) -
      (Real.exp (2*alpha*x)+1)*exprelSlope (2*alpha*x))/(exprel (2*alpha*x))^2 := by
  by_cases hx : x = 0
  · subst x
    rw [(softAbs_deriv_zero _ ha).deriv]
    norm_num [exprel,exprelSlope]
  · have hz : 2*alpha*x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hx
    rw [softAbs_deriv_nonzero ha hx, softAbsSlope, exprel, if_neg hz, exprelSlope, if_neg hz]
    field_simp [hx,ha.ne',softAbs_denominator_ne ha hx] <;> ring

theorem unit_segment_hull (a : RatInterval) (x t : ℝ) (hx : Contains a.real x)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Contains (a.hull (RatInterval.point 0)).real (x*t) := by
  change (↑(min a.lo 0) : ℝ) ≤ x*t ∧ x*t ≤ (↑(max a.hi 0) : ℝ)
  push_cast
  by_cases h : 0 ≤ x
  · exact ⟨(min_le_right _ _).trans (mul_nonneg h ht.1),
      (mul_le_of_le_one_right h ht.2).trans (hx.2.trans (le_max_left _ _))⟩
  · have h' := le_of_not_ge h
    exact ⟨(min_le_left _ _).trans (hx.1.trans (le_mul_of_le_one_right h' ht.2)),
      (mul_nonpos_of_nonpos_of_nonneg h' ht.1).trans (le_max_right _ _)⟩

theorem exprel_segment_box_sound (a b : RatInterval) (terms parts : Nat) (z : ℝ)
    (hz : Contains a.real z) (hb : expBox (a.hull (RatInterval.point 0)) terms parts = some b) :
    Contains b.real (exprel z) ∧ Contains (b.mul (RatInterval.point (2⁻¹))).real (exprelSlope z) := by
  obtain ⟨t, ht, he⟩ := exprel_mean_value z
  obtain ⟨s, hs, hd⟩ := exprel_slope_mean_value z
  constructor
  · rw [he]
    exact exp_box_sound _ _ _ _ _ (unit_segment_hull _ _ _ hz ht) hb
  · rw [hd, div_eq_mul_inv]
    have h := exp_box_sound _ _ _ _ _ (unit_segment_hull _ _ _ hz hs) hb
    have hh : Contains (RatInterval.point (2⁻¹ : ℚ)).real ((2:ℝ)⁻¹) := by
      simpa using rat_point_sound (2⁻¹ : ℚ)
    exact rat_mul_sound _ _ _ _ h hh

/-- Sign-independent enclosure. Finite-budget failure is explicit.
Away from zero the original signed formula is usually sharper. -/
def zeroMetricBox (alpha : ℚ) (terms parts : Nat) (a : RatInterval) : Option ScalarMetricBox := do
  if 0 < alpha then
    let z := (RatInterval.point (2*alpha)).mul a
    let b ← expBox (z.hull (RatInterval.point 0)) terms parts
    let e ← expBox z terms parts
    let n := e.add (RatInterval.point 1)
    let mass ← n.divPositive ((RatInterval.point (2*alpha)).mul b)
    let slope ← ((e.mul b).sub (n.mul (b.mul (RatInterval.point (2⁻¹))))).divPositive (b.mul b)
    if 0 < mass.lo then return ⟨mass,slope⟩ else none
  else none

theorem zero_metric_box_sound (alpha : ℚ) (terms parts : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x) (o : ScalarMetricBox) (ho : zeroMetricBox alpha terms parts a = some o) :
    Contains o.mass.real (softAbs (alpha : ℝ) x) ∧
      Contains o.slope.real (deriv (softAbs (alpha : ℝ)) x) := by
  unfold zeroMetricBox at ho
  split at ho
  next ha =>
    let z := (RatInterval.point (2*alpha)).mul a
    change (do
      let b ← expBox (z.hull (RatInterval.point 0)) terms parts
      let e ← expBox z terms parts
      let n := e.add (RatInterval.point 1)
      let mass ← n.divPositive ((RatInterval.point (2*alpha)).mul b)
      let slope ← ((e.mul b).sub (n.mul (b.mul (RatInterval.point (2⁻¹))))).divPositive (b.mul b)
      if 0 < mass.lo then some ⟨mass,slope⟩ else none) = some o at ho
    cases hb : expBox (z.hull (RatInterval.point 0)) terms parts with
    | none => simp [hb] at ho
    | some b =>
      cases he : expBox z terms parts with
      | none => simp [hb,he] at ho
      | some e =>
        let n := e.add (RatInterval.point 1)
        cases hm : n.divPositive ((RatInterval.point (2*alpha)).mul b) with
        | none => simp [hb,he,← show n = e.add (RatInterval.point 1) from rfl,hm] at ho
        | some m =>
          cases hs : ((e.mul b).sub (n.mul (b.mul (RatInterval.point (2⁻¹))))).divPositive (b.mul b) with
          | none => simp [hb,he,← show n = e.add (RatInterval.point 1) from rfl,hm,hs] at ho
          | some s =>
            simp [hb,he,← show n = e.add (RatInterval.point 1) from rfl,hm,hs] at ho
            rw [← ho.2]
            have ha' : (0:ℝ) < alpha := by exact_mod_cast ha
            have hz := rat_mul_sound _ _ _ _ (rat_point_sound (2*alpha)) hx
            push_cast at hz
            have hz' : Contains z.real (2*(alpha:ℝ)*x) := hz
            obtain ⟨hB,hD⟩ := exprel_segment_box_sound _ _ _ _ _ hz' hb
            have hE := exp_box_sound _ _ _ _ _ hz' he
            have hN := rat_add_sound _ _ _ _ hE (rat_point_sound 1)
            have hC : Contains (RatInterval.point (2*alpha)).real (2*(alpha:ℝ)) := by
              simpa using rat_point_sound (2*alpha)
            have hM := rat_div_positive_sound _ _ _ _ _ hN (rat_mul_sound _ _ _ _ hC hB) hm
            have hS := rat_div_positive_sound _ _ _ _ _
              (rat_sub_sound _ _ _ _ (rat_mul_sound _ _ _ _ hE hB) (rat_mul_sound _ _ _ _ hN hD))
              (rat_mul_sound _ _ _ _ hB hB) hs
            rw [softabs_exprel_mass _ _ ha',softabs_exprel_slope _ _ ha']
            exact ⟨by simpa using hM, by simpa [pow_two] using hS⟩
  next => contradiction

/-- Keep the sharper signed branch when it certifies. -/
def robustScalarMetricBox (alpha : ℚ) (terms parts : Nat) (a : RatInterval) : Option ScalarMetricBox :=
  match scalarMetricBox alpha terms parts a with
  | some o => some o
  | none => zeroMetricBox alpha terms parts a

theorem robust_scalar_metric_box_sound (alpha : ℚ) (terms parts : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x) (o : ScalarMetricBox) (ho : robustScalarMetricBox alpha terms parts a = some o) :
    Contains o.mass.real (softAbs (alpha : ℝ) x) ∧ Contains o.slope.real (deriv (softAbs (alpha : ℝ)) x) := by
  unfold robustScalarMetricBox at ho
  cases h : scalarMetricBox alpha terms parts a with
  | none => exact zero_metric_box_sound _ _ _ _ _ hx _ (by simpa [h] using ho)
  | some m =>
    simp [h] at ho
    rw [← ho]
    exact scalar_metric_box_sound _ _ _ _ _ hx _ h

end AxiomInfer.RMHMC

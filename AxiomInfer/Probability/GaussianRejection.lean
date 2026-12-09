import AxiomInfer.Numerics.ExpBox
import AxiomInfer.MCMC.RealMetropolis
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AxiomInfer.Probability

open MeasureTheory ProbabilityTheory AxiomInfer.Numerics Set
open scoped ENNReal NNReal

/-- The uniform source is open at zero; a zero word cannot be passed to log. -/
noncomputable def openUniform : Measure ℝ := volume.restrict (Ioc 0 1)

theorem open_uniform_probability : IsProbabilityMeasure openUniform := by
  constructor
  simp [openUniform, Measure.restrict_apply_univ, Real.volume_Ioc]

noncomputable def exponentialDraw (u : ℝ) : ℝ := -Real.log u

theorem exponential_draw_measurable : Measurable exponentialDraw := Real.measurable_log.neg

theorem exponential_draw_nonneg (u : ℝ) (hu : u ∈ Ioc 0 1) : 0 ≤ exponentialDraw u := by
  exact neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)

theorem exponential_draw_le_iff (u x : ℝ) (hu : 0 < u) :
    exponentialDraw u ≤ x ↔ Real.exp (-x) ≤ u := by
  rw [exponentialDraw, ← Real.le_log_iff_exp_le hu]
  constructor <;> intro h <;> linarith

/-- The actual inverse-log transform has the normalized exponential law. -/
theorem exponential_draw_law : openUniform.map exponentialDraw = expMeasure 1 := by
  letI := open_uniform_probability
  letI : IsProbabilityMeasure (openUniform.map exponentialDraw) := (Measure.isProbabilityMeasure_map_iff exponential_draw_measurable.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply exponential_draw_measurable measurableSet_Iic, openUniform,
    Measure.restrict_apply (measurableSet_Iic.preimage exponential_draw_measurable),
    ← ofReal_cdf (expMeasure 1) x, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
  by_cases hx : 0 ≤ x
  · have hpos := Real.exp_pos (-x)
    have he : exponentialDraw ⁻¹' Iic x ∩ Ioc 0 1 = Icc (Real.exp (-x)) 1 := by
      ext u
      constructor
      · rintro ⟨hu, h⟩
        exact ⟨(exponential_draw_le_iff u x h.1).mp hu,h.2⟩
      · intro h
        have hp := hpos.trans_le h.1
        exact ⟨(exponential_draw_le_iff u x hp).mpr h.1, hp,h.2⟩
    rw [he, Real.volume_Icc, if_pos hx, one_mul]
  · have he : exponentialDraw ⁻¹' Iic x ∩ Ioc 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u h
      exact hx (le_trans (exponential_draw_nonneg u h.2) h.1)
    rw [he,measure_empty,if_neg hx,ENNReal.ofReal_zero]

/-- Symmetric unit Laplace proposal, obtained by attaching an independent
fair sign to an exponential draw. -/
noncomputable def laplaceDraw (negative : Bool) (u : ℝ) : ℝ :=
  if negative then -exponentialDraw u else exponentialDraw u

noncomputable def laplaceLaw : Measure ℝ :=
  (1/2 : ℝ≥0∞) • (expMeasure 1 + (expMeasure 1).map (fun x : ℝ => -x))

theorem laplace_draw_law :
    (1/2 : ℝ≥0∞) • (openUniform.map (laplaceDraw false) + openUniform.map (laplaceDraw true)) = laplaceLaw := by
  have h : laplaceDraw true = (fun x : ℝ => -x) ∘ exponentialDraw := rfl
  rw [show laplaceDraw false = exponentialDraw by rfl, h, ← Measure.map_map measurable_neg exponential_draw_measurable,
    exponential_draw_law, laplaceLaw]

theorem laplace_law_probability : IsProbabilityMeasure laplaceLaw := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  letI : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ => -x)) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  constructor
  simp only [laplaceLaw,Measure.smul_apply,Measure.add_apply,measure_univ,smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)

/-- Density of the reflected exponential law. -/
theorem reflected_exp_density : (expMeasure 1).map (fun x : ℝ => -x) =
    (volume : Measure ℝ).withDensity (fun x => exponentialPDF 1 (-x)) := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have he : expMeasure 1 = (volume : Measure ℝ).withDensity (exponentialPDF 1) := rfl
  rw [he]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_neg]
  have hfneg : Measurable (fun x : ℝ => f (-x)) := hf.comp measurable_neg
  have hmneg : Measurable (fun x : ℝ => exponentialPDF 1 (-x)) := hm.comp measurable_neg
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hfneg,
    lintegral_withDensity_eq_lintegral_mul _ hmneg hf]
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp (hmneg.mul hf)]
  simp [Pi.mul_apply,Function.comp_def]

noncomputable def laplacePDF (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-|x|)/2)

theorem laplace_density : laplaceLaw = (volume : Measure ℝ).withDensity laplacePDF := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have he : expMeasure 1 = (volume : Measure ℝ).withDensity (exponentialPDF 1) := rfl
  have hmneg : Measurable (fun x : ℝ => exponentialPDF 1 (-x)) := hm.comp measurable_neg
  rw [laplaceLaw, reflected_exp_density, he, ← withDensity_add_left hm,
    ← withDensity_smul _ (hm.add hmneg)]
  apply withDensity_congr_ae
  have hzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hzero] with x hx
  change (1/2 : ℝ≥0∞) * (exponentialPDF 1 x + exponentialPDF 1 (-x)) = laplacePDF x
  by_cases hp : 0 < x
  · rw [exponentialPDF_of_nonneg hp.le, exponentialPDF_of_neg (neg_neg_of_pos hp), add_zero, one_mul,
      laplacePDF, abs_of_pos hp, show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    congr 1 <;> ring
  · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
    rw [exponentialPDF_of_neg hn, exponentialPDF_of_nonneg (neg_nonneg.mpr hn.le), zero_add, one_mul,
      laplacePDF, abs_of_neg hn, show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    congr 1 <;> ring

/-- Gaussian rejection using a unit Laplace proposal. No trigonometric
functions, no truncation of the tails, and no numerical normalizer. -/
noncomputable def gaussianAccept (x : ℝ) : ℝ := Real.exp (-((|x|-1)^2/2))

theorem gaussian_accept_probability (x : ℝ) : 0 < gaussianAccept x ∧ gaussianAccept x ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (|x|-1)])⟩

noncomputable def gaussianSuccessMass : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2*Real.pi) * Real.exp (-(1/2 : ℝ))/2)

theorem gaussian_success_positive : 0 < gaussianSuccessMass := by
  unfold gaussianSuccessMass
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem gaussian_accepted_density (x : ℝ) :
    laplacePDF x * ENNReal.ofReal (gaussianAccept x) = gaussianSuccessMass * gaussianPDF 0 1 x := by
  unfold laplacePDF gaussianAccept gaussianSuccessMass gaussianPDF
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-|x|)/2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt (2*Real.pi)*Real.exp (-(1/2 : ℝ))/2)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have hs : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  rw [show Real.exp (-|x|)/2 * Real.exp (-((|x|-1)^2/2)) =
      Real.exp (-|x|-((|x|-1)^2/2))/2 by
        calc
          _ = (Real.exp (-|x|)*Real.exp (-((|x|-1)^2/2)))/2 := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2,
    show -|x|-((|x|-1)^2/2) = -(1/2 : ℝ) + -(x^2/2) by nlinarith [sq_abs x], Real.exp_add]
  field_simp

/-- Accepted subprobability measure: proportional to the actual normalized
Gaussian. Independent uniform accept/reject realizes this density. -/
theorem gaussian_accepted_measure : laplaceLaw.withDensity (fun x => ENNReal.ofReal (gaussianAccept x)) =
    gaussianSuccessMass • gaussianReal 0 1 := by
  rw [laplace_density, ← withDensity_mul _ (by unfold laplacePDF; fun_prop) (by unfold gaussianAccept; fun_prop),
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0), ← withDensity_smul _ (measurable_gaussianPDF 0 1)]
  congr 1
  funext x
  exact gaussian_accepted_density x

/-- Probability of the accepted event for the independent uniform. -/
theorem gaussian_accept_uniform_mass (x : ℝ) : openUniform {u | u ≤ gaussianAccept x} = ENNReal.ofReal (gaussianAccept x) := by
  change openUniform (Iic (gaussianAccept x)) = _
  rw [openUniform, Measure.restrict_apply measurableSet_Iic]
  have h : Iic (gaussianAccept x) ∩ Ioc 0 1 = Ioc 0 (gaussianAccept x) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨ha,hb,hc⟩; exact ⟨hb,ha⟩
    · rintro ⟨ha,hb⟩; exact ⟨hb,ha,hb.trans (gaussian_accept_probability x).2⟩
  rw [h, Real.volume_Ioc, sub_zero]

/-- Three-way numerical decision: ambiguous is NOT a rejection. The outer
Option is failure to certify; the inner Option is the actual trial result. -/
def gaussianTrialBox (terms parts fuel : Nat) (negative : Bool) (u v : RatInterval) : Option (Option RatInterval) := do
  let lu ← logInterval u terms parts fuel
  let lv ← logInterval v terms parts fuel
  let r := lu.neg
  let s := r.sub (RatInterval.point 1)
  let h := ((s.mul s).mul (RatInterval.point (-1/2)))
  if lv.hi ≤ h.lo then some (some (if negative then r.neg else r))
  else if h.hi < lv.lo then some none else none

noncomputable def gaussianTrial (negative : Bool) (u v : ℝ) : Option ℝ :=
  if Real.log v ≤ -((exponentialDraw u-1)^2/2) then some (laplaceDraw negative u) else none

theorem gaussian_trial_box_sound (terms parts fuel : Nat) (negative : Bool) (u v : RatInterval)
    (ur vr : ℝ) (hu : Contains u.real ur) (hv : Contains v.real vr) (result : Option RatInterval)
    (h : gaussianTrialBox terms parts fuel negative u v = some result) :
    Option.Rel (fun box x => Contains box.real x) result (gaussianTrial negative ur vr) := by
  unfold gaussianTrialBox at h
  cases hlu : logInterval u terms parts fuel with
  | none => simp [hlu] at h
  | some lu =>
    cases hlv : logInterval v terms parts fuel with
    | none => simp [hlu,hlv] at h
    | some lv =>
      simp [hlu,hlv] at h
      have hr : Contains lu.neg.real (exponentialDraw ur) := rat_neg_sound _ _ (log_interval_sound _ _ _ _ _ _ hu hlu)
      have hl := log_interval_sound _ _ _ _ _ _ hv hlv
      let s := lu.neg.sub (RatInterval.point 1)
      have hs : Contains s.real (exponentialDraw ur-1) := rat_sub_sound _ _ _ _ hr (rat_point_sound 1)
      have hh := rat_mul_sound (s.mul s) (RatInterval.point (-1/2)) _ _ (rat_mul_sound _ _ _ _ hs hs) (rat_point_sound (-1/2))
      have hh' : Contains ((s.mul s).mul (RatInterval.point (-1/2))).real (-((exponentialDraw ur-1)^2/2)) := by
        convert hh using 1 <;> push_cast <;> ring
      split at h
      next hle =>
        have htest := hl.2.trans ((show (lv.hi : ℝ) ≤ ((s.mul s).mul (RatInterval.point (-1/2))).lo by exact_mod_cast hle).trans hh'.1)
        rw [← Option.some.inj h, gaussianTrial, if_pos htest]
        apply Option.Rel.some
        cases negative
        · exact hr
        · exact rat_neg_sound _ _ hr
      next _ =>
        split at h
        next hlt =>
          have htest := hh'.2.trans_lt ((show (((s.mul s).mul (RatInterval.point (-1/2))).hi : ℝ) < lv.lo by exact_mod_cast hlt).trans_le hl.1)
          rw [← Option.some.inj h, gaussianTrial, if_neg (not_le_of_gt htest)]
          exact Option.Rel.none
        next => contradiction

/-- Actual accepted event under independent Laplace proposal and uniform
acceptance draw. This connects the executable trial's acceptance threshold
with the subprobability density, not only a pointwise identity. -/
theorem gaussian_accepted_event (s : Set ℝ) (hs : MeasurableSet s) :
    (laplaceLaw.prod openUniform) {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ≤ gaussianAccept z.1} =
      gaussianSuccessMass * gaussianReal 0 1 s := by
  letI := open_uniform_probability
  have hm : Measurable gaussianAccept := by unfold gaussianAccept; fun_prop
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ≤ gaussianAccept z.1} :=
    (hs.preimage measurable_fst).inter (measurableSet_le measurable_snd (hm.comp measurable_fst))
  rw [Measure.prod_apply hset, ← smul_eq_mul, ← Measure.smul_apply, ← gaussian_accepted_measure,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ≤ gaussianAccept z.1} = {u | u ≤ gaussianAccept x} := by
      ext u; simp [hx]
    rw [he,gaussian_accept_uniform_mass,Set.indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ≤ gaussianAccept z.1} = ∅ := by
      ext u; simp [hx]
    rw [he,measure_empty,Set.indicator_of_notMem hx]

theorem gaussian_success_le_one : gaussianSuccessMass ≤ 1 := by
  letI := open_uniform_probability
  letI := laplace_law_probability
  have h := gaussian_accepted_event Set.univ MeasurableSet.univ
  simp only [measure_univ,mul_one] at h
  rw [← h]
  calc
    _ ≤ (laplaceLaw.prod openUniform) Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- The log-domain branch used in the executable trial is precisely the
acceptance event on the specified uniform domain. -/
theorem gaussian_trial_accept_iff (negative : Bool) (u v : ℝ)
    (hu : u ∈ Ioc 0 1) (hv : v ∈ Ioc 0 1) :
    gaussianTrial negative u v = some (laplaceDraw negative u) ↔ v ≤ gaussianAccept (laplaceDraw negative u) := by
  have hn := exponential_draw_nonneg u hu
  have he : |laplaceDraw negative u| = exponentialDraw u := by
    cases negative <;> simp [laplaceDraw,abs_of_nonneg hn]
  rw [gaussianTrial,gaussianAccept,he]
  split
  next h => simp [ (Real.log_le_iff_le_exp hv.1).mp h]
  next h =>
    have ht : Real.exp (-((exponentialDraw u-1)^2/2)) < v :=
      lt_of_not_ge (fun h' => h ((Real.log_le_iff_le_exp hv.1).mpr h'))
    simp [not_le_of_gt ht]

structure GaussianDraw (A : Type*) where
  negative : Bool
  proposalUniform : A
  acceptUniform : A

def GaussianDrawContains (b : GaussianDraw RatInterval) (r : GaussianDraw ℝ) : Prop :=
  b.negative = r.negative ∧ Contains b.proposalUniform.real r.proposalUniform ∧ Contains b.acceptUniform.real r.acceptUniform

/-- Bounded retries. A genuine rejection consumes the next trial; an
uncertain numerical comparison aborts this attempt for refinement.
Exhaustion returns `some none`, never a substitute variate. -/
def gaussianRunBox (terms parts fuel : Nat) : List (GaussianDraw RatInterval) → Option (Option RatInterval)
  | [] => some none
  | b::bs => match gaussianTrialBox terms parts fuel b.negative b.proposalUniform b.acceptUniform with
    | none => none
    | some none => gaussianRunBox terms parts fuel bs
    | some (some x) => some (some x)

noncomputable def gaussianRun : List (GaussianDraw ℝ) → Option ℝ
  | [] => none
  | r::rs => match gaussianTrial r.negative r.proposalUniform r.acceptUniform with
    | none => gaussianRun rs
    | some x => some x

theorem gaussian_run_box_sound (terms parts fuel : Nat) (bs : List (GaussianDraw RatInterval))
    (rs : List (GaussianDraw ℝ)) (h : List.Forall₂ GaussianDrawContains bs rs)
    (out : Option RatInterval) (ho : gaussianRunBox terms parts fuel bs = some out) :
    Option.Rel (fun box x => Contains box.real x) out (gaussianRun rs) := by
  induction h generalizing out with
  | nil => simp [gaussianRunBox] at ho; subst out; exact Option.Rel.none
  | cons hbr hrest ih =>
    rename_i b r bs rs
    rw [gaussianRunBox] at ho
    cases ht : gaussianTrialBox terms parts fuel b.negative b.proposalUniform b.acceptUniform with
    | none => simp [ht] at ho
    | some result =>
      have hr := gaussian_trial_box_sound terms parts fuel b.negative _ _ _ _ hbr.2.1 hbr.2.2 result ht
      rw [hbr.1] at hr
      cases hs : gaussianTrial r.negative r.proposalUniform r.acceptUniform with
      | none =>
        rw [hs] at hr
        cases hr
        simp [ht] at ho
        simpa [gaussianRun,hs] using ih out ho
      | some x =>
        rw [hs] at hr
        cases hr with
        | some hx =>
          simp [ht] at ho
          subst out
          simpa [gaussianRun,hs] using (Option.Rel.some hx : Option.Rel (fun (box : RatInterval) (x : ℝ) => Contains box.real x) (some _) (some x))


/-- Scale a standard normal by the square root of its target variance. -/
theorem gaussian_variance_scale (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => Real.sqrt (v : ℝ)*z) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  exact Real.sq_sqrt v.coe_nonneg

def gaussianScaleBox (variance z : RatInterval) (fuel : Nat) : Option RatInterval := do
  let s ← sqrtInterval variance fuel
  return s.mul z

theorem gaussian_scale_box_sound (variance z : RatInterval) (v x : ℝ) (fuel : Nat)
    (hv : Contains variance.real v) (hx : Contains z.real x) (out : RatInterval)
    (h : gaussianScaleBox variance z fuel = some out) : Contains out.real (Real.sqrt v*x) := by
  unfold gaussianScaleBox at h
  cases hs : sqrtInterval variance fuel with
  | none => simp [hs] at h
  | some s =>
    simp [hs] at h
    rw [← h]
    exact rat_mul_sound _ _ _ _ (sqrt_interval_sound _ _ _ _ hv hs) hx

end AxiomInfer.Probability

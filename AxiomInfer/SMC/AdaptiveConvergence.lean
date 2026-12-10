import AxiomInfer.SMC.AdaptiveVariance
import AxiomInfer.SMC.NormalizedConvergence

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- L2 integrability and the correct real mean follow from the actual
first and second nonnegative moments. No conditional-on-success law is
used in these conclusions. -/
theorem adaptive_run_real_moments (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, AdaptiveBounded s M) (hc : ScheduleCompatible stages f) :
    let law := adaptiveRun stages (initialPopulation (n := n) μ)
    let g := fun y : ScaledPopulation X n => (scaledTest f y).toReal
    MemLp g 2 law ∧
      (∫ y, g y ∂law) = (∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ).toReal ∧
      variance g law ≤ runVarianceBound stages.length n M B := by
  let law := adaptiveRun stages (initialPopulation (n := n) μ)
  let g := fun y : ScaledPopulation X n => (scaledTest f y).toReal
  let m := ∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ
  let err := ((stages.length : ℝ≥0∞)+1) * (M^stages.length*B)^2 * (n : ℝ≥0∞)⁻¹
  letI := initial_population_probability (n := n) μ
  letI : IsProbabilityMeasure law := adaptive_run_probability _ _
  have hmean := adaptive_run_unbiased hn stages μ f hf hc
  have hmoment := initial_adaptive_second_moment_bound hn stages μ f hf M B hM1 hMfinite hB hb hM hc
  change (∫⁻ y, (scaledTest f y)^2 ∂law) ≤ m^2+err at hmoment
  have hfin : M^stages.length*B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMfinite) hB
  have hm : m ≠ ∞ := ne_top_of_le_ne_top hfin
    (probability_lintegral_le_bound μ _ _ (fun x => by
      simpa only [reference_schedule_length] using fk_backward_le_bound (referenceSchedule stages) f M B hb (reference_schedule_bounded stages M hM) x))
  have herr : err ≠ ∞ := by
    unfold err
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (ENNReal.pow_ne_top hfin))
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne'))
  have hrhs : m^2+err ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hm,herr⟩
  have hsqfin : (∫⁻ y, (scaledTest f y)^2 ∂law) ≠ ∞ := ne_top_of_le_ne_top hrhs hmoment
  have hg : Measurable g := ENNReal.measurable_toReal.comp (scaled_test_measurable (n := n) f hf)
  have hsf := (scaled_test_measurable (n := n) f hf).pow_const 2
  have hs : ∀ᵐ y ∂law, scaledTest f y < ∞ := by
    filter_upwards [ae_lt_top hsf hsqfin] with y hy
    by_contra ht
    have he : scaledTest f y = ∞ := top_le_iff.mp (not_lt.mp ht)
    simp [he] at hy
  have hgi : MemLp g 2 law := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    have h := integrable_toReal_of_lintegral_ne_top hsf.aemeasurable hsqfin
    simpa only [ENNReal.toReal_pow, g] using h
  have hgmean : (∫ y, g y ∂law) = m.toReal := by
    rw [show (∫ y, g y ∂law) = (∫⁻ y, scaledTest f y ∂law).toReal from
      integral_toReal (scaled_test_measurable f hf).aemeasurable hs]
    exact congrArg ENNReal.toReal hmean
  have hgsq : (∫ y, (g y)^2 ∂law) = (∫⁻ y, (scaledTest f y)^2 ∂law).toReal := by
    simpa only [ENNReal.toReal_pow, g] using integral_toReal hsf.aemeasurable (ae_lt_top hsf hsqfin)
  refine ⟨hgi,hgmean,?_⟩
  rw [variance_eq_sub hgi, hgmean]
  change (∫ y, (g y)^2 ∂law) - m.toReal^2 ≤ _
  rw [hgsq]
  have h := (ENNReal.toReal_le_toReal hsqfin hrhs).mpr hmoment
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top hm) herr, ENNReal.toReal_pow] at h
  have herrreal : err.toReal = runVarianceBound stages.length n M B := by
    unfold err runVarianceBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]
    simp [ENNReal.toReal_pow, ENNReal.toReal_mul, div_eq_mul_inv]
  rw [herrreal] at h
  exact sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))

/-- Finite-horizon concentration for the true unnormalized SMC estimator
under a compatible predictable schedule with bounded nonnegative potentials and
bounded measurable nonnegative tests. -/
theorem adaptive_run_chebyshev (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, AdaptiveBounded s M) (hc : ScheduleCompatible stages f)
    (δ : ℝ) (hδ : 0 < δ) :
    adaptiveRun stages (initialPopulation (n := n) μ)
      {y | δ ≤ |(scaledTest f y).toReal - (∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ).toReal|} ≤
      ENNReal.ofReal (runVarianceBound stages.length n M B / δ^2) := by
  letI := initial_population_probability (n := n) μ
  letI := adaptive_run_probability (n := n) stages (initialPopulation μ)
  obtain ⟨hLp,hmean,hvar⟩ := adaptive_run_real_moments hn stages μ f hf M B hM1 hMfinite hB hb hM hc
  have h := meas_ge_le_variance_div_sq hLp hδ
  rw [hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg δ)))

/-- Normalizing-constant estimator concentration (including zero evidence
outcomes). The ideal evidence is not required to be strictly positive. -/
theorem adaptive_evidence_chebyshev (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (M : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞)
    (hM : ∀ s ∈ stages, AdaptiveBounded s M) (hc : ScheduleCompatible stages (fun _ => 1)) (δ : ℝ) (hδ : 0 < δ) :
    adaptiveRun stages (initialPopulation (n := n) μ)
      {y | δ ≤ |y.1.toReal - (∫⁻ x, fkBackward (referenceSchedule stages) (fun _ => 1) x ∂μ).toReal|} ≤
      ENNReal.ofReal (runVarianceBound stages.length n M 1 / δ^2) := by
  simpa only [scaledTest, empirical_one hn, mul_one] using
    adaptive_run_chebyshev hn stages μ (fun _ => 1) measurable_const M 1 hM1 hMfinite (by simp) (fun _ => le_rfl) hM hc δ hδ

/-- Concentration of the actual normalized population estimate, with
extinction counted as failure, by two applications of the joint-law
Chebyshev bounds. The numerator and denominator may be dependent. -/
theorem adaptive_normalized_chebyshev (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, AdaptiveBounded s M)
    (hc : ScheduleCompatible stages f) (hcz : ScheduleCompatible stages (fun _ => 1))
    (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (∫⁻ x, fkBackward (referenceSchedule stages) (fun _ => 1) x ∂μ).toReal) :
    let a := (∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ).toReal
    let z := (∫⁻ x, fkBackward (referenceSchedule stages) (fun _ => 1) x ∂μ).toReal
    let t := ratioTolerance a z δ
    adaptiveRun stages (initialPopulation (n := n) μ)
      {y | y.1.toReal = 0 ∨ δ ≤ |(empiricalTest f y.2).toReal-a/z|} ≤
      ENNReal.ofReal (runVarianceBound stages.length n M B / t^2) +
      ENNReal.ofReal (runVarianceBound stages.length n M 1 / t^2) := by
  dsimp only
  let a := (∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ).toReal
  let z := (∫⁻ x, fkBackward (referenceSchedule stages) (fun _ => 1) x ∂μ).toReal
  let t := ratioTolerance a z δ
  let law := adaptiveRun stages (initialPopulation (n := n) μ)
  have ht := ratio_tolerance_positive a z δ hz hδ
  calc
    _ ≤ law ({y | t ≤ |(scaledTest f y).toReal-a|} ∪ {y | t ≤ |y.1.toReal-z|}) :=
      measure_mono (normalized_bad_subset f a z δ hz hδ)
    _ ≤ law {y | t ≤ |(scaledTest f y).toReal-a|} + law {y | t ≤ |y.1.toReal-z|} := measure_union_le _ _
    _ ≤ _ := add_le_add (adaptive_run_chebyshev hn stages μ f hf M B hM1 hMfinite hB hb hM hc t ht)
      (adaptive_evidence_chebyshev hn stages μ M hM1 hMfinite hM hcz t ht)

/-- The policy can change with particle count and depend on incoming
populations. A common finite reference schedule and uniform compatibility
and bounds give consistency, without conditioning on a selected branch. -/
theorem adaptive_normalized_convergence (family : (k : Nat) → List (AdaptiveStage X k))
    (reference : List (ContinuousStage X)) (href : ∀ k, referenceSchedule (family k) = reference)
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ k s, s ∈ family k → AdaptiveBounded s M)
    (hc : ∀ k, ScheduleCompatible (family k) f) (hcz : ∀ k, ScheduleCompatible (family k) (fun _ => 1))
    (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (∫⁻ x, fkBackward reference (fun _ => 1) x ∂μ).toReal) :
    let a := (∫⁻ x, fkBackward reference f x ∂μ).toReal
    let z := (∫⁻ x, fkBackward reference (fun _ => 1) x ∂μ).toReal
    Tendsto (fun k : Nat => adaptiveRun (family k) (initialPopulation (n := k) μ)
      {y | y.1.toReal = 0 ∨ δ ≤ |(empiricalTest f y.2).toReal-a/z|}) atTop (𝓝 0) := by
  dsimp only
  let a := (∫⁻ x, fkBackward reference f x ∂μ).toReal
  let z := (∫⁻ x, fkBackward reference (fun _ => 1) x ∂μ).toReal
  let t := ratioTolerance a z δ
  have hlim := (variance_bound_tendsto_zero reference.length M B t).add
    (variance_bound_tendsto_zero reference.length M 1 t)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : Nat)] with k hk
  have hz' : 0 < (∫⁻ x, fkBackward (referenceSchedule (family k)) (fun _ => 1) x ∂μ).toReal := by
    rw [href k]
    exact hz
  have h := adaptive_normalized_chebyshev hk (family k) μ f hf M B hM1 hMfinite hB hb (hM k) (hc k) (hcz k) δ hδ hz'
  dsimp only at h
  have hlen : (family k).length = reference.length := by
    rw [← reference_schedule_length (family k), href k]
  rw [href k, hlen] at h
  exact h

/-- Resampling with unit potential and identity mutation may be skipped
on any measurable set while preserving every measurable test action.
This covers a concrete adaptive resampling policy, not only evidence. -/
theorem unit_identity_stage_skip_compatible (s : AdaptiveStage X n) (hs : s.alternative = none)
    (hw : ∀ x, s.reference.potential x = 1) (hm : s.reference.mutation = Kernel.id)
    (f : X → ℝ≥0∞) (hf : Measurable f) : AdaptiveCompatible s f := by
  apply adaptive_compatible_of_pointwise
  intro x
  simp [hs, optionalTest, fkTest, hw, hm, Kernel.lintegral_id' hf]

end AxiomInfer.SMC

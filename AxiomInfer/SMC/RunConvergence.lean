import AxiomInfer.SMC.MultistageVariance

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- The nonasymptotic bound for the ideal nonnegative test estimator is
(T+1) times the squared propagated test bound, divided by particle count.
Here the same uniform potential bound is used at each stage. -/
noncomputable def runVarianceBound (T n : Nat) (M B : ℝ≥0∞) : ℝ :=
  ((T : ℝ)+1) * (M.toReal^T*B.toReal)^2 / (n : ℝ)

/-- The initial independent particle law is a probability measure. -/
theorem initial_population_probability (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (initialPopulation (n := n) μ) := by
  unfold initialPopulation
  exact Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun y : Fin n → X => ((1 : ℝ≥0∞),y)) from measurable_const.prodMk measurable_id).aemeasurable |>.mpr inferInstance

/-- L2 integrability and the correct real mean follow from the actual
first and second nonnegative moments. No conditional-on-success law is
used in these conclusions. -/
theorem run_real_moments (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M) :
    let law := continuousRun stages (initialPopulation (n := n) μ)
    let g := fun y : ScaledPopulation X n => (scaledTest f y).toReal
    MemLp g 2 law ∧
      (∫ y, g y ∂law) = (∫⁻ x, fkBackward stages f x ∂μ).toReal ∧
      variance g law ≤ runVarianceBound stages.length n M B := by
  let law := continuousRun stages (initialPopulation (n := n) μ)
  let g := fun y : ScaledPopulation X n => (scaledTest f y).toReal
  let m := ∫⁻ x, fkBackward stages f x ∂μ
  let err := ((stages.length : ℝ≥0∞)+1) * (M^stages.length*B)^2 * (n : ℝ≥0∞)⁻¹
  letI := initial_population_probability (n := n) μ
  letI : IsProbabilityMeasure law := continuous_run_probability _ _
  have hmean := continuous_run_unbiased hn stages μ f hf
  have hmoment := initial_run_second_moment_bound hn stages μ f hf M B hMfinite hB hb hM
  change (∫⁻ y, (scaledTest f y)^2 ∂law) ≤ m^2+err at hmoment
  have hc : M^stages.length*B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMfinite) hB
  have hm : m ≠ ∞ := ne_top_of_le_ne_top hc
    (probability_lintegral_le_bound μ _ _ (fk_backward_le_bound stages f M B hb hM))
  have herr : err ≠ ∞ := by
    unfold err
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (ENNReal.pow_ne_top hc))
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
under a fixed finite schedule with bounded nonnegative potentials and
bounded measurable nonnegative tests. -/
theorem continuous_run_chebyshev (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M)
    (δ : ℝ) (hδ : 0 < δ) :
    continuousRun stages (initialPopulation (n := n) μ)
      {y | δ ≤ |(scaledTest f y).toReal - (∫⁻ x, fkBackward stages f x ∂μ).toReal|} ≤
      ENNReal.ofReal (runVarianceBound stages.length n M B / δ^2) := by
  letI := initial_population_probability (n := n) μ
  letI := continuous_run_probability (n := n) stages (initialPopulation μ)
  obtain ⟨hLp,hmean,hvar⟩ := run_real_moments hn stages μ f hf M B hMfinite hB hb hM
  have h := meas_ge_le_variance_div_sq hLp hδ
  rw [hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg δ)))

/-- Normalizing-constant estimator concentration (including zero evidence
outcomes). The ideal evidence is not required to be strictly positive. -/
theorem continuous_evidence_chebyshev (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (M : ℝ≥0∞) (hMfinite : M ≠ ∞)
    (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    continuousRun stages (initialPopulation (n := n) μ)
      {y | δ ≤ |y.1.toReal - (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal|} ≤
      ENNReal.ofReal (runVarianceBound stages.length n M 1 / δ^2) := by
  simpa only [scaledTest, empirical_one hn, mul_one] using
    continuous_run_chebyshev hn stages μ (fun _ => 1) measurable_const M 1 hMfinite (by simp) (fun _ => le_rfl) hM δ hδ

/-- The actual ideal evidence estimator converges in probability as
particle count tends to infinity, for a FIXED finite stage schedule.
No claim is made for growing horizons or adaptive schedules. -/
theorem continuous_evidence_convergence (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (M : ℝ≥0∞) (hMfinite : M ≠ ∞)
    (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : Nat => continuousRun stages (initialPopulation (n := n) μ)
      {y | δ ≤ |y.1.toReal - (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : Nat => ENNReal.ofReal (runVarianceBound stages.length n M 1 / δ^2)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (((stages.length : ℝ)+1) * (M.toReal^stages.length)^2 / δ^2)
    have he (n : Nat) : runVarianceBound stages.length n M 1 / δ^2 =
        (((stages.length : ℝ)+1) * (M.toReal^stages.length)^2 / δ^2) / (n : ℝ) := by
      simp only [runVarianceBound, ENNReal.toReal_one, mul_one]
      ring
    simp_rw [he]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : Nat)] with k hk
  exact continuous_evidence_chebyshev hk stages μ M hMfinite hM δ hδ

end AxiomInfer.SMC

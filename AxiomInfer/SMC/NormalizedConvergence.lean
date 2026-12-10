import AxiomInfer.SMC.RunConvergence

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

/-- A common absolute-error tolerance for numerator and evidence. It
also guarantees strictly positive estimated evidence. -/
noncomputable def ratioTolerance (a z δ : ℝ) : ℝ :=
  min (z / 2) (δ * z / (2 * (1 + |a / z|)))

theorem ratio_tolerance_positive (a z δ : ℝ) (hz : 0 < z) (hδ : 0 < δ) :
    0 < ratioTolerance a z δ := by
  unfold ratioTolerance
  exact lt_min (by positivity) (div_pos (mul_pos hδ hz) (by positivity))

/-- Strict control of both unnormalized quantities certifies a positive
estimated denominator and an accurate ratio. No independence needed. -/
theorem ratio_error_control (a z x y δ : ℝ) (hz : 0 < z) (hδ : 0 < δ)
    (hx : |x-a| < ratioTolerance a z δ) (hy : |y-z| < ratioTolerance a z δ) :
    0 < y ∧ |x/y-a/z| < δ := by
  let t := ratioTolerance a z δ
  have ht1 : t ≤ z/2 := min_le_left _ _
  have ht2 : t ≤ δ*z/(2*(1+|a/z|)) := min_le_right _ _
  have hy2 : z/2 < y := by
    have h := (abs_lt.mp (hy.trans_le ht1)).1
    linarith
  have hy0 : 0 < y := by linarith
  have hza : (a/z)*z = a := div_mul_cancel₀ _ hz.ne'
  have hsub : x-(a/z)*y = (x-a) - (a/z)*(y-z) := by linarith [hza]
  have habs : |x-(a/z)*y| ≤ |x-a| + |a/z| * |y-z| := by
    rw [hsub, ← abs_mul]
    simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le (x-a) (0 : ℝ) ((a/z)*(y-z)))
  have hmul := mul_le_mul_of_nonneg_left hy.le (abs_nonneg (a/z))
  have hlt : |x-(a/z)*y| < (1+|a/z|)*t := by
    calc
      _ ≤ |x-a| + |a/z| * |y-z| := habs
      _ < t + |a/z| *t := add_lt_add_of_lt_of_le hx hmul
      _ = _ := by ring
  have htbound : (1+|a/z|)*t ≤ δ*z/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(1+|a/z|) by positivity)).mp ht2
    linarith only [show t*(2*(1+|a/z|)) = 2*((1+|a/z|)*t) by ring, h]
  have hlt' := hlt.trans_le htbound
  have hdy : δ*z/2 < δ*y := by nlinarith only [mul_lt_mul_of_pos_left hy2 hδ]
  refine ⟨hy0,?_⟩
  have he : x/y-a/z = (x-(a/z)*y)/y := by field_simp [hy0.ne']
  rw [he, abs_div, abs_of_nonneg hy0.le, div_lt_iff₀ hy0]
  exact hlt'.trans hdy

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- On positive finite evidence, the ratio of the actual scaled test
and evidence equals the actual empirical population test. -/
theorem normalized_population_eq_ratio (f : X → ℝ≥0∞) (y : ScaledPopulation X n)
    (hy : 0 < y.1.toReal) :
    (scaledTest f y).toReal / y.1.toReal = (empiricalTest f y.2).toReal := by
  rw [scaledTest, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hy.ne']

/-- The error event includes zero evidence, so it never reports a
successful normalized estimate based on extinction/fallback draws. -/
theorem normalized_bad_subset (f : X → ℝ≥0∞) (a z δ : ℝ)
    (hz : 0 < z) (hδ : 0 < δ) :
    {y : ScaledPopulation X n | y.1.toReal = 0 ∨ δ ≤ |(empiricalTest f y.2).toReal-a/z|} ⊆
      {y | ratioTolerance a z δ ≤ |(scaledTest f y).toReal-a|} ∪
      {y | ratioTolerance a z δ ≤ |y.1.toReal-z|} := by
  intro y hy
  by_contra hb
  have ht : |(scaledTest f y).toReal-a| < ratioTolerance a z δ ∧
      |y.1.toReal-z| < ratioTolerance a z δ := by
    simpa only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] using hb
  obtain ⟨hp,hr⟩ := ratio_error_control a z _ _ δ hz hδ ht.1 ht.2
  rw [normalized_population_eq_ratio f y hp] at hr
  exact hy.elim hp.ne' (not_le.mpr hr)

/-- Concentration of the actual normalized population estimate, with
extinction counted as failure, by two applications of the joint-law
Chebyshev bounds. The numerator and denominator may be dependent. -/
theorem continuous_normalized_chebyshev (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M)
    (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal) :
    let a := (∫⁻ x, fkBackward stages f x ∂μ).toReal
    let z := (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal
    let t := ratioTolerance a z δ
    continuousRun stages (initialPopulation (n := n) μ)
      {y | y.1.toReal = 0 ∨ δ ≤ |(empiricalTest f y.2).toReal-a/z|} ≤
      ENNReal.ofReal (runVarianceBound stages.length n M B / t^2) +
      ENNReal.ofReal (runVarianceBound stages.length n M 1 / t^2) := by
  dsimp only
  let a := (∫⁻ x, fkBackward stages f x ∂μ).toReal
  let z := (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal
  let t := ratioTolerance a z δ
  let law := continuousRun stages (initialPopulation (n := n) μ)
  have ht := ratio_tolerance_positive a z δ hz hδ
  calc
    _ ≤ law ({y | t ≤ |(scaledTest f y).toReal-a|} ∪ {y | t ≤ |y.1.toReal-z|}) :=
      measure_mono (normalized_bad_subset f a z δ hz hδ)
    _ ≤ law {y | t ≤ |(scaledTest f y).toReal-a|} + law {y | t ≤ |y.1.toReal-z|} := measure_union_le _ _
    _ ≤ _ := add_le_add (continuous_run_chebyshev hn stages μ f hf M B hMfinite hB hb hM t ht)
      (continuous_evidence_chebyshev hn stages μ M hMfinite hM t ht)

/-- At fixed positive tolerance the Chebyshev bound vanishes with N. -/
theorem variance_bound_tendsto_zero (T : Nat) (M B : ℝ≥0∞) (t : ℝ) :
    Tendsto (fun n : Nat => ENNReal.ofReal (runVarianceBound T n M B / t^2)) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (((T : ℝ)+1)*(M.toReal^T*B.toReal)^2/t^2)
  have he (n : Nat) : runVarianceBound T n M B / t^2 =
      (((T : ℝ)+1)*(M.toReal^T*B.toReal)^2/t^2)/(n : ℝ) := by
    unfold runVarianceBound
    ring
  simp_rw [he]
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

/-- Consistency of normalized empirical estimates at a fixed horizon,
with positive true evidence and extinction explicitly in the error event. -/
theorem continuous_normalized_convergence (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M)
    (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal) :
    let a := (∫⁻ x, fkBackward stages f x ∂μ).toReal
    let z := (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal
    Tendsto (fun n : Nat => continuousRun stages (initialPopulation (n := n) μ)
      {y | y.1.toReal = 0 ∨ δ ≤ |(empiricalTest f y.2).toReal-a/z|}) atTop (𝓝 0) := by
  dsimp only
  let a := (∫⁻ x, fkBackward stages f x ∂μ).toReal
  let z := (∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ).toReal
  let t := ratioTolerance a z δ
  have hlim := (variance_bound_tendsto_zero stages.length M B t).add
    (variance_bound_tendsto_zero stages.length M 1 t)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : Nat)] with k hk
  exact continuous_normalized_chebyshev hk stages μ f hf M B hMfinite hB hb hM δ hδ hz

end AxiomInfer.SMC

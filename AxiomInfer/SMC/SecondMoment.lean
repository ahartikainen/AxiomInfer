import AxiomInfer.SMC.ConditionalVariance

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- Uniform nonnegative test bounds are preserved by the empirical mean. -/
theorem empirical_test_le_bound (hn : 0 < n) (f : X → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : ∀ x, f x ≤ B) (x : Fin n → X) : empiricalTest f x ≤ B := by
  calc
    empiricalTest f x ≤ (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, B := by
      exact mul_le_mul_right (Finset.sum_le_sum fun i _ => hf (x i)) _
    _ = B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp), one_mul]

/-- A probability integral preserves a uniform upper bound. -/
theorem probability_lintegral_le_bound (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ≥0∞) (B : ℝ≥0∞) (hf : ∀ x, f x ≤ B) : ∫⁻ x, f x ∂ν ≤ B := by
  calc
    ∫⁻ x, f x ∂ν ≤ ∫⁻ _x, B ∂ν := lintegral_mono hf
    _ = B := by simp

/-- The nonnegative and real-valued implementations of the average agree
when all test values are finite. -/
theorem empirical_test_toReal (f : X → ℝ≥0∞) (hf : ∀ x, f x ≠ ∞)
    (x : Fin n → X) : (empiricalTest f x).toReal = empiricalReal (fun y => (f y).toReal) x := by
  simp [empiricalTest, empiricalReal, ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => hf (x i))]

/-- The actual independent-product offspring law has a nonnegative
second-moment bound. This uses the checked real conditional variance,
not an assumed variance contract on the particle population. -/
theorem empirical_second_moment_bound (hn : 0 < n) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ≥0∞) (hf : Measurable f) (B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ x, f x ≤ B) :
    ∫⁻ x, (empiricalTest (n := n) f x)^2 ∂Measure.pi (fun _ : Fin n => ν) ≤
      (∫⁻ y, f y ∂ν)^2 + B^2 * (n : ℝ≥0∞)⁻¹ := by
  let P := Measure.pi (fun _ : Fin n => ν)
  let g : X → ℝ := fun x => (f x).toReal
  have hfinite (x : X) : f x ≠ ∞ := ne_top_of_le_ne_top hB (hb x)
  have hg : Measurable g := ENNReal.measurable_toReal.comp hf
  have hgb (x : X) : |g x| ≤ B.toReal := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (hfinite x) hB).mpr (hb x)
  have hLp : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable B.toReal
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb x)
  have hEmp : MemLp (empiricalReal (n := n) g) 2 P := empirical_real_memLp ν g hLp
  have hvar : evariance (empiricalReal (n := n) g) P ≤ B^2 * (n : ℝ≥0∞)⁻¹ := by
    rw [← hEmp.ofReal_variance_eq, empirical_real_variance hn ν g hLp]
    calc
      _ ≤ ENNReal.ofReal (B.toReal^2 / (n : ℝ)) := ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (bounded_real_variance ν g hg B.toReal hgb) (by positivity))
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hB, ENNReal.ofReal_natCast, div_eq_mul_inv]
  have he (x : Fin n → X) : ‖empiricalReal g x‖ₑ = empiricalTest f x := by
    rw [← empirical_test_toReal f hfinite x, Real.eNorm_toReal]
    exact ne_top_of_le_ne_top hB (empirical_test_le_bound hn f B hb x)
  have hmean : ENNReal.ofReal ((∫ x, empiricalReal (n := n) g x ∂P)^2) =
      (∫⁻ y, f y ∂ν)^2 := by
    rw [empirical_real_expectation hn ν g hLp]
    have h := integral_toReal (μ := ν) hf.aemeasurable
      (Eventually.of_forall fun y => lt_top_iff_ne_top.mpr (hfinite y))
    change (∫ y, g y ∂ν) = _ at h
    rw [h, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB (probability_lintegral_le_bound ν f B hb))]
  have h := evariance_def' hEmp.aestronglyMeasurable
  simp_rw [he] at h
  rw [hmean] at h
  rw [h] at hvar
  exact tsub_le_iff_left.mp hvar

/-- The actual scaled SMC kernel has a second-moment bound which keeps
its dependence on the incoming random evidence factor. Extinction is
included (the next evidence factor is zero). -/
theorem scaled_kernel_second_moment_bound (hn : 0 < n) (s : ContinuousStage X)
    (x : ScaledPopulation X n) (f : X → ℝ≥0∞) (hf : Measurable f)
    (B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ y, f y ≤ B) :
    ∫⁻ y, (scaledTest f y)^2 ∂scaledKernel s x ≤
      (scaledTest (fkTest s f) x)^2 + (scaledUpdate s x)^2 * B^2 * (n : ℝ≥0∞)⁻¹ := by
  rw [scaled_kernel_apply, lintegral_map ((scaled_test_measurable f hf).pow_const 2)
    (show Measurable (fun y : Fin n → X => (scaledUpdate s x, y)) from measurable_const.prodMk measurable_id)]
  change ∫⁻ y, (scaledUpdate s x * empiricalTest f y)^2 ∂populationKernel s x.2 ≤ _
  simp_rw [mul_pow]
  rw [lintegral_const_mul _ ((empirical_test_measurable f hf).pow_const 2)]
  letI := stage_offspring_probability s x.2
  have h := empirical_second_moment_bound hn (stageOffspring s x.2) f hf B hB hb
  change (∫⁻ y, (empiricalTest (n := n) f y)^2 ∂populationKernel s x.2) ≤ _ at h
  have hp := population_kernel_project hn s x.2 f hf
  calc
    _ ≤ (scaledUpdate s x)^2 * ((∫⁻ y, f y ∂stageOffspring s x.2)^2 + B^2 * (n : ℝ≥0∞)⁻¹) := mul_le_mul_right h _
    _ = _ := by
      rw [← continuous_population_lintegral hn (stageOffspring s x.2) f hf]
      change (scaledUpdate s x)^2 * ((∫⁻ y, empiricalTest f y ∂populationKernel s x.2)^2 + B^2 * (n : ℝ≥0∞)⁻¹) = _
      rw [mul_add, ← mul_pow, scaledUpdate, mul_assoc, hp]
      simp only [scaledTest]
      ac_rfl

end AxiomInfer.SMC

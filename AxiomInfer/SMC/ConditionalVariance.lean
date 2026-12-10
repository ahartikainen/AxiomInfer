import AxiomInfer.SMC.ContinuousRun
import Mathlib.Probability.Moments.Variance

set_option autoImplicit false
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- The real-valued test average of a finite offspring population. -/
noncomputable def empiricalReal (f : X → ℝ) (x : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f (x i)

theorem empirical_real_memLp (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (hf : MemLp f 2 ν) :
    MemLp (empiricalReal (n := n) f) 2 (Measure.pi (fun _ : Fin n => ν)) := by
  have h : MemLp (fun x : Fin n → X => ∑ i, f (x i)) 2 (Measure.pi (fun _ : Fin n => ν)) :=
    memLp_finsetSum _ (fun i _ => hf.comp_measurePreserving (measurePreserving_eval _ i))
  exact h.const_mul _

/-- Exact conditional variance for the actual independent offspring law.
The parent population is fixed here; particles at different stages are
not asserted to be independent. -/
theorem empirical_real_variance (hn : 0 < n) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (hf : MemLp f 2 ν) :
    variance (empiricalReal (n := n) f) (Measure.pi (fun _ : Fin n => ν)) =
      variance f ν / (n : ℝ) := by
  unfold empiricalReal
  rw [variance_const_mul]
  have he : (fun x : Fin n → X => ∑ i, f (x i)) = ∑ i : Fin n, fun x => f (x i) := by
    funext x
    simp
  rw [he, variance_sum_pi (X := fun _ : Fin n => f) (fun _ => hf)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Conditional expectation of the same real average. -/
theorem empirical_real_expectation (hn : 0 < n) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (hf : MemLp f 2 ν) :
    ∫ x, empiricalReal (n := n) f x ∂Measure.pi (fun _ : Fin n => ν) = ∫ y, f y ∂ν := by
  unfold empiricalReal
  have hi (i : Fin n) : Integrable (fun a : Fin n → X => f (a i)) (Measure.pi (fun _ : Fin n => ν)) :=
    (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)).integrable (by norm_num)
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun i : Fin n => fun a : Fin n → X => f (a i)) (fun i _ => hi i)]
  have hEval (i : Fin n) : (∫ x : Fin n → X, f (x i) ∂Measure.pi (fun _ : Fin n => ν)) = ∫ y, f y ∂ν := by
    have h := measurePreserving_eval (fun _ : Fin n => ν) i
    calc
      _ = ∫ y, f y ∂(Measure.pi (fun _ : Fin n => ν)).map (fun x => x i) := by
        symm
        apply integral_map h.measurable.aemeasurable
        rw [h.map_eq]
        exact hf.aestronglyMeasurable
      _ = _ := by rw [h.map_eq]
  simp_rw [hEval,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Apply the independent-product identity to the actual population
kernel, including its zero-weight fallback. -/
theorem population_conditional_variance (hn : 0 < n) (s : ContinuousStage X) (x : Fin n → X)
    (f : X → ℝ) (hf : MemLp f 2 (stageOffspring s x)) :
    variance (empiricalReal f) (populationKernel s x) = variance f (stageOffspring s x) / (n : ℝ) := by
  letI := stage_offspring_probability s x
  exact empirical_real_variance hn _ f hf

/-- Carrying the accumulated evidence multiplies the conditional variance
by the square of the deterministic next-stage evidence factor. -/
theorem scaled_population_conditional_variance (hn : 0 < n) (s : ContinuousStage X) (x : ScaledPopulation X n)
    (f : X → ℝ) (hf : MemLp f 2 (stageOffspring s x.2)) :
    variance (fun y : Fin n → X => (scaledUpdate s x).toReal * empiricalReal f y) (populationKernel s x.2) =
      (scaledUpdate s x).toReal ^ 2 * (variance f (stageOffspring s x.2) / (n : ℝ)) := by
  rw [variance_const_mul, population_conditional_variance hn s x.2 f hf]

/-- A nonasymptotic conditional error bound, with no independence
assumption between the input and output populations. -/
theorem population_conditional_chebyshev (hn : 0 < n) (s : ContinuousStage X) (x : Fin n → X)
    (f : X → ℝ) (hf : MemLp f 2 (stageOffspring s x)) (δ : ℝ) (hδ : 0 < δ) :
    populationKernel s x {y | δ ≤ |empiricalReal f y - ∫ z, f z ∂stageOffspring s x|} ≤
      ENNReal.ofReal ((variance f (stageOffspring s x) / (n : ℝ)) / δ ^ 2) := by
  letI := stage_offspring_probability s x
  change (Measure.pi (fun _ : Fin n => stageOffspring s x))
    {y | δ ≤ |empiricalReal f y - ∫ z, f z ∂stageOffspring s x|} ≤ _
  have h := meas_ge_le_variance_div_sq (empirical_real_memLp (n := n) _ f hf) hδ
  rw [empirical_real_variance hn _ f hf,empirical_real_expectation hn _ f hf] at h
  exact h

/-- The same variance identity expressed directly under the actual scaled
Markov kernel, rather than a separately postulated conditional measure. -/
theorem scaled_kernel_real_variance (hn : 0 < n) (s : ContinuousStage X) (x : ScaledPopulation X n)
    (f : X → ℝ) (hm : Measurable f) (hf : MemLp f 2 (stageOffspring s x.2)) :
    variance (fun y : ScaledPopulation X n => y.1.toReal * empiricalReal f y.2) (scaledKernel s x) =
      (scaledUpdate s x).toReal ^ 2 * (variance f (stageOffspring s x.2) / (n : ℝ)) := by
  have hmap : Measurable (fun y : Fin n → X => (scaledUpdate s x,y)) := measurable_const.prodMk measurable_id
  have htest : Measurable (fun y : ScaledPopulation X n => y.1.toReal * empiricalReal f y.2) := by
    apply (ENNReal.measurable_toReal.comp measurable_fst).mul
    have hs (i : Fin n) : Measurable (fun y : ScaledPopulation X n => f (y.2 i)) :=
      hm.comp ((measurable_pi_apply i).comp measurable_snd)
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => hs i)
  rw [scaled_kernel_apply,variance_map htest.aemeasurable hmap.aemeasurable]
  exact scaled_population_conditional_variance hn s x f hf

/-- A bounded real test has variance at most the square of its bound.
The second-moment hypothesis follows from boundedness and measurability. -/
theorem bounded_real_variance (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (hm : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : variance f ν ≤ C ^ 2 := by
  have hf : MemLp f 2 ν := MemLp.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  calc
    variance f ν ≤ ∫ y, f y ^ 2 ∂ν := variance_le_expectation_sq hf.aestronglyMeasurable
    _ ≤ ∫ _y, C ^ 2 ∂ν := integral_mono_ae hf.integrable_sq (integrable_const _) (Filter.Eventually.of_forall fun y => by
      change f y ^ 2 ≤ C ^ 2
      rw [← sq_abs (f y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2)
    _ = C ^ 2 := by simp

/-- Uniform conditional concentration for bounded tests. For fixed error
threshold this bound decays as 1/n, regardless of the parent population. -/
theorem population_bounded_chebyshev (hn : 0 < n) (s : ContinuousStage X) (x : Fin n → X)
    (f : X → ℝ) (hm : Measurable f) (C δ : ℝ) (hC : ∀ y, |f y| ≤ C) (hδ : 0 < δ) :
    populationKernel s x {y | δ ≤ |empiricalReal f y - ∫ z, f z ∂stageOffspring s x|} ≤
      ENNReal.ofReal ((C ^ 2 / (n : ℝ)) / δ ^ 2) := by
  letI := stage_offspring_probability s x
  have hf : MemLp f 2 (stageOffspring s x) := MemLp.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
  exact (population_conditional_chebyshev hn s x f hf δ hδ).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (bounded_real_variance _ f hm C hC) (by positivity)) (sq_nonneg δ)))

end AxiomInfer.SMC

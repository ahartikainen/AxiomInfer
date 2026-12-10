import AxiomInfer.SMC.SecondMoment

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- A common potential bound controls the backward test at every stage. -/
theorem fk_backward_le_bound (stages : List (ContinuousStage X))
    (f : X → ℝ≥0∞) (M B : ℝ≥0∞) (hf : ∀ x, f x ≤ B)
    (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M) (x : X) :
    fkBackward stages f x ≤ M^stages.length * B := by
  induction stages generalizing x with
  | nil => simpa [fkBackward] using hf x
  | cons s ss ih =>
    have ht (t : ContinuousStage X) (h : t ∈ ss) := hM t (List.mem_cons_of_mem s h)
    letI := s.markovMutation
    have hb := probability_lintegral_le_bound (s.mutation x) (fkBackward ss f) _ (ih ht)
    calc
      fkBackward (s::ss) f x ≤ M * (M^ss.length * B) :=
        mul_le_mul' (hM s (by simp) x) hb
      _ = _ := by simp [List.length_cons, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- The evidence scale in one actual stage is bounded by the previous
scale times the potential bound, even when the weights vanish. -/
theorem scaled_update_le_bound (hn : 0 < n) (s : ContinuousStage X)
    (x : ScaledPopulation X n) (M : ℝ≥0∞) (hM : ∀ y, s.potential y ≤ M) :
    scaledUpdate s x ≤ x.1 * M := by
  unfold scaledUpdate stageFactor
  rw [mul_comm (∑ i, s.potential (x.2 i))]
  exact mul_le_mul_right (empirical_test_le_bound hn s.potential M hM x.2) _

/-- The actual next-stage law has its deterministic evidence coordinate. -/
theorem scaled_kernel_evidence_second_moment (s : ContinuousStage X) (x : ScaledPopulation X n) :
    ∫⁻ y, y.1^2 ∂scaledKernel s x = (scaledUpdate s x)^2 := by
  rw [scaled_kernel_apply, lintegral_map (measurable_fst.pow_const 2)
    (show Measurable (fun y : Fin n → X => (scaledUpdate s x,y)) from measurable_const.prodMk measurable_id)]
  letI := population_kernel_markov (n := n) s
  simp

/-- A second-moment bound after one bind of the actual scaled kernel. -/
theorem bound_evidence_second_moment (hn : 0 < n) (s : ContinuousStage X)
    (law : Measure (ScaledPopulation X n)) (M : ℝ≥0∞) (hM : ∀ x, s.potential x ≤ M) :
    ∫⁻ y, y.1^2 ∂law.bind (scaledKernel s) ≤ M^2 * ∫⁻ x, x.1^2 ∂law := by
  rw [Measure.lintegral_bind (scaledKernel s).measurable.aemeasurable
    (measurable_fst.pow_const 2).aemeasurable, ← lintegral_const_mul _ (measurable_fst.pow_const 2)]
  apply lintegral_mono
  intro x
  change (∫⁻ y, y.1^2 ∂scaledKernel s x) ≤ M^2 * x.1^2
  rw [scaled_kernel_evidence_second_moment, ← mul_pow, mul_comm M]
  exact pow_le_pow_left' (scaled_update_le_bound hn s x M hM) 2

/-- Integrating the conditional second moment over any incoming law. The
backward-test term carries all dependence on earlier populations; the
remaining error is proportional to the second moment of the evidence. -/
theorem bind_scaled_second_moment_bound (hn : 0 < n) (s : ContinuousStage X)
    (law : Measure (ScaledPopulation X n)) (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ x, f x ≤ B) (hM : ∀ x, s.potential x ≤ M) :
    ∫⁻ y, (scaledTest f y)^2 ∂law.bind (scaledKernel s) ≤
      (∫⁻ x, (scaledTest (fkTest s f) x)^2 ∂law) +
        ((M*B)^2 * (n : ℝ≥0∞)⁻¹) * (∫⁻ x, x.1^2 ∂law) := by
  have hm := (scaled_test_measurable (n := n) (fkTest s f) (fk_test_measurable s f hf)).pow_const 2
  rw [Measure.lintegral_bind (scaledKernel s).measurable.aemeasurable
    ((scaled_test_measurable f hf).pow_const 2).aemeasurable,
    ← lintegral_const_mul _ (measurable_fst.pow_const 2), ← lintegral_add_left hm]
  apply lintegral_mono
  intro x
  refine (scaled_kernel_second_moment_bound hn s x f hf B hB hb).trans ?_
  apply add_le_add_right
  calc
    (scaledUpdate s x)^2 * B^2 * (n : ℝ≥0∞)⁻¹ ≤
        (x.1*M)^2 * B^2 * (n : ℝ≥0∞)⁻¹ := by
      gcongr
      exact scaled_update_le_bound hn s x M hM
    _ = _ := by simp only [mul_pow]; ring

/-- Finite-horizon second-moment propagation through the actual sequence
of Markov population kernels. The bound is valid for any initial law,
and does not require independence of populations at different times. -/
theorem continuous_run_second_moment_bound (hn : 0 < n) (stages : List (ContinuousStage X))
    (law : Measure (ScaledPopulation X n)) (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M) :
    ∫⁻ y, (scaledTest f y)^2 ∂continuousRun stages law ≤
      (∫⁻ x, (scaledTest (fkBackward stages f) x)^2 ∂law) +
        ((stages.length : ℝ≥0∞) * (M^stages.length * B)^2 * (n : ℝ≥0∞)⁻¹) *
          (∫⁻ x, x.1^2 ∂law) := by
  induction stages generalizing law with
  | nil => simp [continuousRun, fkBackward]
  | cons s ss ih =>
    let c : ℝ≥0∞ := M^ss.length * B
    let L : ℝ≥0∞ := (ss.length : ℝ≥0∞)
    let a : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹
    let E : ℝ≥0∞ := ∫⁻ x, x.1^2 ∂law
    let F : ℝ≥0∞ := ∫⁻ x, (scaledTest (fkBackward (s::ss) f) x)^2 ∂law
    have hs : ∀ x, s.potential x ≤ M := hM s (by simp)
    have ht : ∀ t ∈ ss, ∀ x, t.potential x ≤ M := fun t h => hM t (List.mem_cons_of_mem s h)
    have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMfinite) hB
    have hback : ∀ x, fkBackward ss f x ≤ c := fk_backward_le_bound ss f M B hb ht
    have h1 := bind_scaled_second_moment_bound hn s law (fkBackward ss f)
      (fk_backward_measurable ss f hf) M c hc hback hs
    have h2 := bound_evidence_second_moment hn s law M hs
    calc
      ∫⁻ y, (scaledTest f y)^2 ∂continuousRun (s::ss) law ≤
          (∫⁻ x, (scaledTest (fkBackward ss f) x)^2 ∂law.bind (scaledKernel s)) +
            (L*c^2*a) * (∫⁻ x, x.1^2 ∂law.bind (scaledKernel s)) :=
        ih (law.bind (scaledKernel s)) ht
      _ ≤ F + ((M*c)^2*a)*E + (L*c^2*a)*(M^2*E) :=
        add_le_add h1 (mul_le_mul_right h2 _)
      _ = _ := by
        change F + ((M*c)^2*a)*E + (L*c^2*a)*(M^2*E) =
          F + (((s::ss).length : ℝ≥0∞)*(M^(s::ss).length*B)^2*a)*E
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ M ss.length]
        unfold c L
        simp only [mul_pow, add_mul, one_mul]
        ring

/-- Starting with the actual independent initial population adds exactly
one more empirical-average error term to the finite-horizon bound. -/
theorem initial_run_second_moment_bound (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, ∀ x, s.potential x ≤ M) :
    ∫⁻ y, (scaledTest f y)^2 ∂continuousRun stages (initialPopulation (n := n) μ) ≤
      (∫⁻ x, fkBackward stages f x ∂μ)^2 +
        ((stages.length : ℝ≥0∞)+1) * (M^stages.length*B)^2 * (n : ℝ≥0∞)⁻¹ := by
  let P := Measure.pi (fun _ : Fin n => μ)
  have hm : Measurable (fun y : Fin n → X => ((1 : ℝ≥0∞),y)) := measurable_const.prodMk measurable_id
  have hscale : (∫⁻ x, x.1^2 ∂initialPopulation (n := n) μ) = 1 := by
    rw [initialPopulation, lintegral_map (measurable_fst.pow_const 2) hm]
    simp
  have hback := fk_backward_measurable stages f hf
  have hinit : (∫⁻ x, (scaledTest (fkBackward stages f) x)^2 ∂initialPopulation (n := n) μ) =
      ∫⁻ x, (empiricalTest (fkBackward stages f) x)^2 ∂P := by
    rw [initialPopulation, lintegral_map ((scaled_test_measurable _ hback).pow_const 2) hm]
    simp [scaledTest, P]
  have hc : M^stages.length*B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMfinite) hB
  have he := empirical_second_moment_bound (n := n) hn μ (fkBackward stages f) hback _ hc
    (fk_backward_le_bound stages f M B hb hM)
  have h := continuous_run_second_moment_bound (n := n) hn stages (initialPopulation μ) f hf M B hMfinite hB hb hM
  rw [hscale, mul_one, hinit] at h
  refine h.trans ((add_le_add_left he _).trans ?_)
  apply le_of_eq
  ring

end AxiomInfer.SMC

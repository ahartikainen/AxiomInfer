import AxiomInfer.SMC.AdaptiveSchedule

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- Common uniform bound on every possible weight. A skip is separately
bounded by one because it leaves evidence unchanged. -/
def AdaptiveBounded (s : AdaptiveStage X n) (M : ℝ≥0∞) : Prop :=
  (∀ x, s.reference.potential x ≤ M) ∧
  ∀ t, s.alternative = some t → ∀ x, t.potential x ≤ M

/-- Conditional bound for the evidence second moment, including a skip.
The upper bound M >= 1 accounts for the skip's unit multiplier. -/
theorem adaptive_kernel_evidence_bound (hn : 0 < n) (s : AdaptiveStage X n)
    (x : ScaledPopulation X n) (M : ℝ≥0∞) (hM1 : 1 ≤ M) (hM : AdaptiveBounded s M) :
    ∫⁻ y, y.1^2 ∂adaptiveKernel s x ≤ M^2 * x.1^2 := by
  have bound (t : ContinuousStage X) (ht : ∀ y, t.potential y ≤ M) :
      ∫⁻ y, y.1^2 ∂scaledKernel t x ≤ M^2 * x.1^2 := by
    rw [scaled_kernel_evidence_second_moment, ← mul_pow, mul_comm M]
    exact pow_le_pow_left' (scaled_update_le_bound hn t x M ht) 2
  classical
  rw [adaptive_kernel_apply]
  split_ifs with h
  · cases he : s.alternative with
    | none =>
      change (∫⁻ y, y.1^2 ∂(Kernel.id : Kernel (ScaledPopulation X n) (ScaledPopulation X n)) x) ≤ _
      rw [Kernel.lintegral_id' (measurable_fst.pow_const 2)]
      calc
        x.1^2 = 1 * x.1^2 := (one_mul _).symm
        _ ≤ M^2 * x.1^2 := mul_le_mul' (by simpa using pow_le_pow_left' hM1 2) le_rfl
    | some t =>
      exact bound t (hM.2 t he)
  · exact bound s.reference hM.1

/-- The selected conditional second moment is bounded using the same
reference backward test, under the explicit compatibility condition. -/
theorem adaptive_kernel_test_bound (hn : 0 < n) (s : AdaptiveStage X n)
    (x : ScaledPopulation X n) (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ y, f y ≤ B)
    (hM : AdaptiveBounded s M) (hc : AdaptiveCompatible s f) :
    ∫⁻ y, (scaledTest f y)^2 ∂adaptiveKernel s x ≤
      (scaledTest (fkTest s.reference f) x)^2 + (x.1*M)^2 * B^2 * (n : ℝ≥0∞)⁻¹ := by
  have bound (t : ContinuousStage X) (ht : ∀ y, t.potential y ≤ M) :
      ∫⁻ y, (scaledTest f y)^2 ∂scaledKernel t x ≤
        (scaledTest (fkTest t f) x)^2 + (x.1*M)^2 * B^2 * (n : ℝ≥0∞)⁻¹ := by
    refine (scaled_kernel_second_moment_bound hn t x f hf B hB hb).trans ?_
    gcongr
    exact scaled_update_le_bound hn t x M ht
  classical
  rw [adaptive_kernel_apply]
  split_ifs with h
  · have heq : scaledTest (optionalTest s.alternative f) x = scaledTest (fkTest s.reference f) x := by
      unfold scaledTest
      rw [hc x h]
    cases he : s.alternative with
    | none =>
      change (∫⁻ y, (scaledTest f y)^2 ∂(Kernel.id : Kernel (ScaledPopulation X n) (ScaledPopulation X n)) x) ≤ _
      rw [Kernel.lintegral_id' ((scaled_test_measurable f hf).pow_const 2)]
      rw [he] at heq
      change scaledTest f x = _ at heq
      rw [heq]
      exact le_self_add
    | some t =>
      rw [he] at heq
      change scaledTest (fkTest t f) x = _ at heq
      rw [← heq]
      exact bound t (hM.2 t he)
  · exact bound s.reference hM.1

theorem adaptive_bind_evidence_bound (hn : 0 < n) (s : AdaptiveStage X n)
    (law : Measure (ScaledPopulation X n)) (M : ℝ≥0∞) (hM1 : 1 ≤ M)
    (hM : AdaptiveBounded s M) :
    ∫⁻ y, y.1^2 ∂law.bind (adaptiveKernel s) ≤ M^2 * ∫⁻ x, x.1^2 ∂law := by
  rw [Measure.lintegral_bind (adaptiveKernel s).measurable.aemeasurable
    (measurable_fst.pow_const 2).aemeasurable, ← lintegral_const_mul _ (measurable_fst.pow_const 2)]
  exact lintegral_mono (fun x => adaptive_kernel_evidence_bound hn s x M hM1 hM)

theorem adaptive_bind_test_bound (hn : 0 < n) (s : AdaptiveStage X n)
    (law : Measure (ScaledPopulation X n)) (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ x, f x ≤ B)
    (hM : AdaptiveBounded s M) (hc : AdaptiveCompatible s f) :
    ∫⁻ y, (scaledTest f y)^2 ∂law.bind (adaptiveKernel s) ≤
      (∫⁻ x, (scaledTest (fkTest s.reference f) x)^2 ∂law) +
        ((M*B)^2 * (n : ℝ≥0∞)⁻¹) * (∫⁻ x, x.1^2 ∂law) := by
  have hm := (scaled_test_measurable (n := n) (fkTest s.reference f) (fk_test_measurable s.reference f hf)).pow_const 2
  rw [Measure.lintegral_bind (adaptiveKernel s).measurable.aemeasurable
    ((scaled_test_measurable f hf).pow_const 2).aemeasurable,
    ← lintegral_const_mul _ (measurable_fst.pow_const 2), ← lintegral_add_left hm]
  apply lintegral_mono
  intro x
  refine (adaptive_kernel_test_bound hn s x f hf M B hB hb hM hc).trans ?_
  apply le_of_eq
  simp only [mul_pow]
  ring

theorem reference_schedule_length (stages : List (AdaptiveStage X n)) :
    (referenceSchedule stages).length = stages.length := by simp [referenceSchedule]

theorem reference_schedule_bounded (stages : List (AdaptiveStage X n)) (M : ℝ≥0∞)
    (hM : ∀ s ∈ stages, AdaptiveBounded s M) :
    ∀ t ∈ referenceSchedule stages, ∀ x, t.potential x ≤ M := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact (hM s hs).1

/-- The same finite-horizon second-moment propagation holds for genuine
predictable switching (including skips), with compatibility imposed on
all reference continuation tests. -/
theorem adaptive_run_second_moment_bound (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (law : Measure (ScaledPopulation X n)) (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, AdaptiveBounded s M)
    (hc : ScheduleCompatible stages f) :
    ∫⁻ y, (scaledTest f y)^2 ∂adaptiveRun stages law ≤
      (∫⁻ x, (scaledTest (fkBackward (referenceSchedule stages) f) x)^2 ∂law) +
        ((stages.length : ℝ≥0∞) * (M^stages.length * B)^2 * (n : ℝ≥0∞)⁻¹) *
          (∫⁻ x, x.1^2 ∂law) := by
  induction stages generalizing law with
  | nil => simp [adaptiveRun, referenceSchedule, fkBackward]
  | cons s ss ih =>
    let c : ℝ≥0∞ := M^ss.length * B
    let L : ℝ≥0∞ := (ss.length : ℝ≥0∞)
    let a : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹
    let E : ℝ≥0∞ := ∫⁻ x, x.1^2 ∂law
    let F : ℝ≥0∞ := ∫⁻ x, (scaledTest (fkBackward (referenceSchedule (s::ss)) f) x)^2 ∂law
    have hs : AdaptiveBounded s M := hM s (by simp)
    have ht : ∀ t ∈ ss, AdaptiveBounded t M := fun t h => hM t (List.mem_cons_of_mem s h)
    have hcomp : AdaptiveCompatible s (fkBackward (referenceSchedule ss) f) ∧ ScheduleCompatible ss f := hc
    have hcfin : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMfinite) hB
    have hback : ∀ x, fkBackward (referenceSchedule ss) f x ≤ c := by
      intro x
      simpa only [reference_schedule_length, c] using
        fk_backward_le_bound (referenceSchedule ss) f M B hb (reference_schedule_bounded ss M ht) x
    have h1 := adaptive_bind_test_bound hn s law (fkBackward (referenceSchedule ss) f)
      (fk_backward_measurable _ f hf) M c hcfin hback hs hcomp.1
    have h2 := adaptive_bind_evidence_bound hn s law M hM1 hs
    calc
      ∫⁻ y, (scaledTest f y)^2 ∂adaptiveRun (s::ss) law ≤
          (∫⁻ x, (scaledTest (fkBackward (referenceSchedule ss) f) x)^2 ∂law.bind (adaptiveKernel s)) +
            (L*c^2*a) * (∫⁻ x, x.1^2 ∂law.bind (adaptiveKernel s)) :=
        ih (law.bind (adaptiveKernel s)) ht hcomp.2
      _ ≤ F + ((M*c)^2*a)*E + (L*c^2*a)*(M^2*E) :=
        add_le_add h1 (mul_le_mul_right h2 _)
      _ = _ := by
        change F + ((M*c)^2*a)*E + (L*c^2*a)*(M^2*E) =
          F + (((s::ss).length : ℝ≥0∞)*(M^(s::ss).length*B)^2*a)*E
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ M ss.length]
        unfold c L
        simp only [mul_pow, add_mul, one_mul]
        ring

/-- Initial independent sampling adds one empirical-average error term,
just as for a fixed schedule. -/
theorem initial_adaptive_second_moment_bound (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (M B : ℝ≥0∞) (hM1 : 1 ≤ M) (hMfinite : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hM : ∀ s ∈ stages, AdaptiveBounded s M)
    (hc : ScheduleCompatible stages f) :
    ∫⁻ y, (scaledTest f y)^2 ∂adaptiveRun stages (initialPopulation (n := n) μ) ≤
      (∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ)^2 +
        ((stages.length : ℝ≥0∞)+1) * (M^stages.length*B)^2 * (n : ℝ≥0∞)⁻¹ := by
  let P := Measure.pi (fun _ : Fin n => μ)
  have hm : Measurable (fun y : Fin n → X => ((1 : ℝ≥0∞),y)) := measurable_const.prodMk measurable_id
  have hscale : (∫⁻ x, x.1^2 ∂initialPopulation (n := n) μ) = 1 := by
    rw [initialPopulation, lintegral_map (measurable_fst.pow_const 2) hm]
    simp
  have hback := fk_backward_measurable (referenceSchedule stages) f hf
  have hinit : (∫⁻ x, (scaledTest (fkBackward (referenceSchedule stages) f) x)^2 ∂initialPopulation (n := n) μ) =
      ∫⁻ x, (empiricalTest (fkBackward (referenceSchedule stages) f) x)^2 ∂P := by
    rw [initialPopulation, lintegral_map ((scaled_test_measurable _ hback).pow_const 2) hm]
    simp [scaledTest, P]
  have hcfin : M^stages.length*B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hMfinite) hB
  have hbackbound : ∀ x, fkBackward (referenceSchedule stages) f x ≤ M^stages.length*B := by
    intro x
    simpa only [reference_schedule_length] using
      fk_backward_le_bound (referenceSchedule stages) f M B hb (reference_schedule_bounded stages M hM) x
  have he := empirical_second_moment_bound (n := n) hn μ (fkBackward (referenceSchedule stages) f) hback _ hcfin hbackbound
  have h := adaptive_run_second_moment_bound (n := n) hn stages (initialPopulation μ) f hf M B hM1 hMfinite hB hb hM hc
  rw [hscale, mul_one, hinit] at h
  refine h.trans ((add_le_add_left he _).trans ?_)
  apply le_of_eq
  ring

end AxiomInfer.SMC

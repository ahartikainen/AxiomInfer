import AxiomInfer.SMC.MultistageVariance

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- One predictable binary scheduling decision, made from the incoming
scaled population before drawing any new offspring. The alternative
can be a different stage or a genuine skip (no resampling, no mutation,
no evidence update). The reference schedule is fixed. -/
structure AdaptiveStage (X : Type*) [MeasurableSpace X] (n : Nat) where
  reference : ContinuousStage X
  alternative : Option (ContinuousStage X)
  chooseAlternative : Set (ScaledPopulation X n)
  measurableChoice : MeasurableSet chooseAlternative

noncomputable def optionalKernel (s : Option (ContinuousStage X)) :
    Kernel (ScaledPopulation X n) (ScaledPopulation X n) :=
  match s with
  | none => Kernel.id
  | some t => scaledKernel t

noncomputable def optionalTest (s : Option (ContinuousStage X)) (f : X → ℝ≥0∞) : X → ℝ≥0∞ :=
  match s with
  | none => f
  | some t => fkTest t f

theorem optional_kernel_markov (s : Option (ContinuousStage X)) :
    IsMarkovKernel (optionalKernel (n := n) s) := by
  cases s with
  | none => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel (ScaledPopulation X n) (ScaledPopulation X n)))
  | some t => exact scaled_kernel_markov t

theorem optional_kernel_project (hn : 0 < n) (s : Option (ContinuousStage X))
    (x : ScaledPopulation X n) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, scaledTest f y ∂optionalKernel s x = scaledTest (optionalTest s f) x := by
  cases s with
  | none => exact Kernel.lintegral_id' (scaled_test_measurable f hf) x
  | some t => exact scaled_kernel_project hn t x f hf

/-- Genuine measurable switching of the actual scaled population law,
not a choice of laws conditional on future offspring. -/
noncomputable def adaptiveKernel (s : AdaptiveStage X n) :
    Kernel (ScaledPopulation X n) (ScaledPopulation X n) := by
  classical
  exact Kernel.piecewise s.measurableChoice (optionalKernel s.alternative) (scaledKernel s.reference)

theorem adaptive_kernel_apply (s : AdaptiveStage X n) (x : ScaledPopulation X n) :
    adaptiveKernel s x = (by
      classical
      exact if x ∈ s.chooseAlternative then optionalKernel s.alternative x else scaledKernel s.reference x) := by
  classical
  rfl

theorem adaptive_kernel_markov (s : AdaptiveStage X n) : IsMarkovKernel (adaptiveKernel s) := by
  classical
  letI := optional_kernel_markov (n := n) s.alternative
  letI := scaled_kernel_markov (n := n) s.reference
  unfold adaptiveKernel
  infer_instance

/-- A sufficient target-preserving condition on each incoming population
where the alternative is selected: the two deterministic backward-test
averages agree. This is not implied by equality of the unconditional
fixed-schedule targets. -/
def AdaptiveCompatible (s : AdaptiveStage X n) (f : X → ℝ≥0∞) : Prop :=
  ∀ x ∈ s.chooseAlternative,
    empiricalTest (optionalTest s.alternative f) x.2 = empiricalTest (fkTest s.reference f) x.2

/-- A pointwise equality of the two test actions is a simple sufficient
condition, but the population-specific compatibility above is weaker. -/
theorem adaptive_compatible_of_pointwise (s : AdaptiveStage X n) (f : X → ℝ≥0∞)
    (h : ∀ x, optionalTest s.alternative f x = fkTest s.reference f x) : AdaptiveCompatible s f := by
  intro x hx
  rw [show optionalTest s.alternative f = fkTest s.reference f from funext h]

/-- Project the actual adaptive kernel onto the same backward test as
its reference stage, including a possible genuine skip. -/
theorem adaptive_kernel_project (hn : 0 < n) (s : AdaptiveStage X n)
    (x : ScaledPopulation X n) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hc : AdaptiveCompatible s f) :
    ∫⁻ y, scaledTest f y ∂adaptiveKernel s x = scaledTest (fkTest s.reference f) x := by
  classical
  rw [adaptive_kernel_apply]
  split_ifs with h
  · rw [optional_kernel_project hn s.alternative x f hf, scaledTest, scaledTest, hc x h]
  · exact scaled_kernel_project hn s.reference x f hf

/-- A list of predictable decisions. The policy may depend on the
particle count and incoming population at every stage. -/
noncomputable def adaptiveRun (stages : List (AdaptiveStage X n)) (law : Measure (ScaledPopulation X n)) : Measure (ScaledPopulation X n) :=
  match stages with
  | [] => law
  | s::ss => adaptiveRun ss (law.bind (adaptiveKernel s))

def referenceSchedule (stages : List (AdaptiveStage X n)) : List (ContinuousStage X) :=
  stages.map AdaptiveStage.reference

/-- At each decision, preserve the fixed reference continuation test
for the specific terminal test under consideration. -/
def ScheduleCompatible (stages : List (AdaptiveStage X n)) (f : X → ℝ≥0∞) : Prop :=
  match stages with
  | [] => True
  | s::ss => AdaptiveCompatible s (fkBackward (referenceSchedule ss) f) ∧ ScheduleCompatible ss f

theorem adaptive_run_probability (stages : List (AdaptiveStage X n))
    (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    IsProbabilityMeasure (adaptiveRun stages law) := by
  induction stages generalizing law with
  | nil => exact ‹IsProbabilityMeasure law›
  | cons s ss ih =>
    letI := adaptive_kernel_markov s
    haveI : IsProbabilityMeasure (law.bind (adaptiveKernel s)) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ (adaptiveKernel s).measurable.aemeasurable]
      simp
    exact ih _

/-- The selected sequence has the fixed reference Feynman-Kac first
moment, provided its actual local choices preserve the backward tests.
This applies to arbitrary incoming laws, not only iid populations. -/
theorem adaptive_run_project (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (law : Measure (ScaledPopulation X n)) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hc : ScheduleCompatible stages f) :
    ∫⁻ y, scaledTest f y ∂adaptiveRun stages law =
      ∫⁻ x, scaledTest (fkBackward (referenceSchedule stages) f) x ∂law := by
  induction stages generalizing law with
  | nil => rfl
  | cons s ss ih =>
    have h : AdaptiveCompatible s (fkBackward (referenceSchedule ss) f) ∧ ScheduleCompatible ss f := hc
    change (∫⁻ y, scaledTest f y ∂adaptiveRun ss (law.bind (adaptiveKernel s))) = _
    rw [ih _ h.2, Measure.lintegral_bind (adaptiveKernel s).measurable.aemeasurable
      (scaled_test_measurable _ (fk_backward_measurable _ f hf)).aemeasurable]
    exact lintegral_congr (fun x => adaptive_kernel_project hn s x _ (fk_backward_measurable _ f hf) h.1)

/-- Unbiased unnormalized terminal test for the actual predictable
adaptive run, with explicit reference-continuation compatibility. -/
theorem adaptive_run_unbiased (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    (hc : ScheduleCompatible stages f) :
    ∫⁻ y, scaledTest f y ∂adaptiveRun stages (initialPopulation (n := n) μ) =
      ∫⁻ x, fkBackward (referenceSchedule stages) f x ∂μ := by
  rw [adaptive_run_project hn stages _ f hf hc, initialPopulation,
    lintegral_map (scaled_test_measurable _ (fk_backward_measurable _ f hf))
      (show Measurable (fun y : Fin n → X => ((1 : ℝ≥0∞),y)) from measurable_const.prodMk measurable_id)]
  simp only [scaledTest, one_mul]
  exact continuous_population_lintegral hn μ _ (fk_backward_measurable _ f hf)

/-- In particular, compatibility for the terminal constant one suffices
for evidence unbiasedness, not necessarily every other terminal test. -/
theorem adaptive_evidence_unbiased (hn : 0 < n) (stages : List (AdaptiveStage X n))
    (μ : Measure X) [IsProbabilityMeasure μ] (hc : ScheduleCompatible stages (fun _ => 1)) :
    ∫⁻ y : ScaledPopulation X n, y.1 ∂adaptiveRun stages (initialPopulation μ) =
      ∫⁻ x, fkBackward (referenceSchedule stages) (fun _ => 1) x ∂μ := by
  simpa only [scaledTest, empirical_one hn, mul_one] using
    adaptive_run_unbiased hn stages μ (fun _ => 1) measurable_const hc

/-- Unit potential stages may be skipped on any measurable set without
changing the local evidence expectation. This does not claim that
skipping such a mutation preserves an arbitrary future continuation. -/
theorem unit_stage_skip_compatible (s : AdaptiveStage X n) (hs : s.alternative = none)
    (hw : ∀ x, s.reference.potential x = 1) : AdaptiveCompatible s (fun _ => 1) := by
  apply adaptive_compatible_of_pointwise
  intro x
  letI := s.reference.markovMutation
  simp [hs, optionalTest, fkTest, hw]

end AxiomInfer.SMC

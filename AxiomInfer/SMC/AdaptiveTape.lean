import AxiomInfer.SMC.AdaptiveSchedule
import AxiomInfer.SMC.TapeRefinement
import AxiomInfer.SMC.RunConvergence

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- The selected stage uses one fresh population tape, independently of
which branch is chosen. A genuine skip ignores the entire tape. -/
structure AdaptiveTapeStage (X : Type*) [MeasurableSpace X] (n : Nat) where
  reference : TapeStage X
  alternative : Option (TapeStage X)
  chooseAlternative : Set (ScaledPopulation X n)
  measurableChoice : MeasurableSet chooseAlternative

def AdaptiveTapeStage.spec (t : AdaptiveTapeStage X n) : AdaptiveStage X n :=
  ⟨t.reference.stage, t.alternative.map TapeStage.stage, t.chooseAlternative, t.measurableChoice⟩

noncomputable def optionalTapeStep (t : Option (TapeStage X)) (fallback : Fin n)
    (x : ScaledPopulation X n) (r : PopulationTape n) : ScaledPopulation X n :=
  match t with
  | none => x
  | some s => scaledTapeStep s fallback x r

theorem optional_tape_measurable (t : Option (TapeStage X)) (fallback : Fin n) :
    Measurable (fun z : ScaledPopulation X n × PopulationTape n => optionalTapeStep t fallback z.1 z.2) := by
  cases t with
  | none => exact measurable_fst
  | some s => exact scaled_tape_step_measurable s fallback

theorem optional_tape_law (t : Option (TapeStage X)) (fallback : Fin n) (x : ScaledPopulation X n) :
    (populationTapeLaw n).map (optionalTapeStep t fallback x) = optionalKernel (t.map TapeStage.stage) x := by
  cases t with
  | none =>
    change (populationTapeLaw n).map (fun _ => x) = Kernel.id x
    rw [Measure.map_const, Kernel.id_apply, measure_univ, one_smul]
  | some s => exact scaled_tape_step_law s fallback x

noncomputable def adaptiveTapeStep (t : AdaptiveTapeStage X n) (fallback : Fin n)
    (x : ScaledPopulation X n) (r : PopulationTape n) : ScaledPopulation X n := by
  classical
  exact if x ∈ t.chooseAlternative then optionalTapeStep t.alternative fallback x r
    else scaledTapeStep t.reference fallback x r

theorem adaptive_tape_measurable (t : AdaptiveTapeStage X n) (fallback : Fin n) :
    Measurable (fun z : ScaledPopulation X n × PopulationTape n => adaptiveTapeStep t fallback z.1 z.2) := by
  classical
  exact (optional_tape_measurable t.alternative fallback).ite
    (measurable_fst t.measurableChoice) (scaled_tape_step_measurable t.reference fallback)

theorem adaptive_tape_law (t : AdaptiveTapeStage X n) (fallback : Fin n) (x : ScaledPopulation X n) :
    (populationTapeLaw n).map (adaptiveTapeStep t fallback x) = adaptiveKernel t.spec x := by
  classical
  rw [adaptive_kernel_apply]
  by_cases h : x ∈ t.chooseAlternative
  · rw [show adaptiveTapeStep t fallback x = optionalTapeStep t.alternative fallback x from funext (fun r => by simp [adaptiveTapeStep,h])]
    simpa [AdaptiveTapeStage.spec,h] using optional_tape_law t.alternative fallback x
  · rw [show adaptiveTapeStep t fallback x = scaledTapeStep t.reference fallback x from funext (fun r => by simp [adaptiveTapeStep,h])]
    simpa [AdaptiveTapeStage.spec,h] using scaled_tape_step_law t.reference fallback x

theorem adaptive_tape_pushforward (t : AdaptiveTapeStage X n) (fallback : Fin n)
    (law : Measure (ScaledPopulation X n)) [SFinite law] :
    (law.prod (populationTapeLaw n)).map (fun z => adaptiveTapeStep t fallback z.1 z.2) = law.bind (adaptiveKernel t.spec) := by
  have hm := adaptive_tape_measurable t fallback
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.bind_apply hA (adaptiveKernel t.spec).measurable.aemeasurable]
  apply lintegral_congr
  intro x
  rw [← adaptive_tape_law t fallback x, Measure.map_apply hm.of_uncurry_left hA]
  rfl

noncomputable def adaptiveTapeRun (fallback : Fin n) (stages : List (AdaptiveTapeStage X n))
    (law : Measure (ScaledPopulation X n)) : Measure (ScaledPopulation X n) :=
  match stages with
  | [] => law
  | t::ts => adaptiveTapeRun fallback ts ((law.prod (populationTapeLaw n)).map (fun z => adaptiveTapeStep t fallback z.1 z.2))

theorem adaptive_tape_run_law (fallback : Fin n) (stages : List (AdaptiveTapeStage X n))
    (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    adaptiveTapeRun fallback stages law = adaptiveRun (stages.map AdaptiveTapeStage.spec) law := by
  induction stages generalizing law with
  | nil => rfl
  | cons t ts ih =>
    rw [adaptiveTapeRun, adaptive_tape_pushforward, List.map_cons, adaptiveRun]
    letI := adaptive_kernel_markov t.spec
    haveI : IsProbabilityMeasure (law.bind (adaptiveKernel t.spec)) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ (adaptiveKernel t.spec).measurable.aemeasurable]
      simp
    exact ih _

theorem adaptive_tape_run_unbiased (fallback : Fin n) (stages : List (AdaptiveTapeStage X n))
    (mu : Measure X) [IsProbabilityMeasure mu] (f : X → ℝ≥0∞) (hf : Measurable f)
    (hc : ScheduleCompatible (stages.map AdaptiveTapeStage.spec) f) :
    ∫⁻ y, scaledTest f y ∂adaptiveTapeRun fallback stages (initialPopulation mu) =
      ∫⁻ x, fkBackward (referenceSchedule (stages.map AdaptiveTapeStage.spec)) f x ∂mu := by
  letI := initial_population_probability (n := n) mu
  rw [adaptive_tape_run_law]
  exact adaptive_run_unbiased (Nat.zero_lt_of_lt fallback.isLt) _ mu f hf hc

end AxiomInfer.SMC

import AxiomInfer.SMC.BootstrapFilter
import AxiomInfer.SMC.AnnealingDecision

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- A grid of targets with density q^k relative to the prior. If q is
L^(1/K), grid index K is the intended likelihood-tempered target.
The invariant kernels are supplied, not inferred from a density. -/
structure AnnealingFamily (X : Type*) [MeasurableSpace X] (prior : Measure X) where
  base : X → ℝ≥0∞
  measurableBase : Measurable base
  finiteBase : ∀ x, base x ≠ ∞
  mutation : Nat → Kernel X X
  markov : ∀ k, IsMarkovKernel (mutation k)
  invariant : ∀ k, (prior.withDensity (fun x => base x ^ k)).bind (mutation k) =
    prior.withDensity (fun x => base x ^ k)
  fallback : Measure X
  probabilityFallback : IsProbabilityMeasure fallback

noncomputable def temperedMeasure {prior : Measure X} (a : AnnealingFamily X prior) (k : Nat) : Measure X :=
  prior.withDensity (fun x => a.base x ^ k)

noncomputable def annealStage {prior : Measure X} (a : AnnealingFamily X prior) (k d : Nat) : ContinuousStage X :=
  ⟨fun x => a.base x ^ d,a.measurableBase.pow_const d,fun x => ENNReal.pow_ne_top (a.finiteBase x),
    a.mutation (k+d),a.markov (k+d),a.fallback,a.probabilityFallback⟩

noncomputable def annealSchedule {prior : Measure X} (a : AnnealingFamily X prior) : Nat → List Nat → List (ContinuousStage X)
  | _,[] => []
  | k,d::ds => annealStage a k d :: annealSchedule a (k+d) ds

theorem tempered_zero {prior : Measure X} (a : AnnealingFamily X prior) : temperedMeasure a 0 = prior := by
  simp [temperedMeasure,pow_zero]

theorem tempered_weight_update {prior : Measure X} (a : AnnealingFamily X prior) (k d : Nat) :
    (temperedMeasure a k).withDensity (annealStage a k d).potential = temperedMeasure a (k+d) := by
  unfold temperedMeasure annealStage
  rw [← withDensity_mul prior (a.measurableBase.pow_const k) (a.measurableBase.pow_const d)]
  congr 1
  funext x
  exact (pow_add (a.base x) k d).symm

theorem tempered_stage_update {prior : Measure X} (a : AnnealingFamily X prior) (k d : Nat) :
    ((temperedMeasure a k).withDensity (annealStage a k d).potential).bind (annealStage a k d).mutation =
    temperedMeasure a (k+d) := by
  rw [tempered_weight_update]
  exact a.invariant (k+d)

theorem anneal_stage_test {prior : Measure X} (a : AnnealingFamily X prior) (k d : Nat)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, fkTest (annealStage a k d) f x ∂temperedMeasure a k = ∫⁻ x, f x ∂temperedMeasure a (k+d) := by
  let s := annealStage a k d
  rw [← tempered_stage_update a k d, Measure.lintegral_bind s.mutation.measurable.aemeasurable hf.aemeasurable]
  exact (lintegral_withDensity_eq_lintegral_mul (temperedMeasure a k) s.measurablePotential
    (show Measurable (fun x => ∫⁻ y, f y ∂s.mutation x) from (Measure.measurable_lintegral hf).comp s.mutation.measurable)).symm

/-- The forward target depends only on the sum of grid increments, not
on how the path was partitioned. Mutation occurs at the NEW temperature. -/
theorem anneal_schedule_target {prior : Measure X} (a : AnnealingFamily X prior) (k : Nat) (ds : List Nat)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, fkBackward (annealSchedule a k ds) f x ∂temperedMeasure a k =
    ∫⁻ x, f x ∂temperedMeasure a (k+ds.sum) := by
  induction ds generalizing k with
  | nil => simp [annealSchedule,fkBackward]
  | cons d ds ih =>
    simp only [annealSchedule,fkBackward,List.sum_cons]
    rw [anneal_stage_test a k d _ (fk_backward_measurable _ f hf),ih (k+d),Nat.add_assoc]

theorem anneal_schedule_unbiased {prior : Measure X} [IsProbabilityMeasure prior] (a : AnnealingFamily X prior)
    (hn : 0 < n) (ds : List Nat) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂continuousRun (annealSchedule a 0 ds) (initialPopulation prior) =
    ∫⁻ x, f x ∂temperedMeasure a ds.sum := by
  rw [continuous_run_unbiased hn _ prior f hf]
  simpa only [tempered_zero,Nat.zero_add] using anneal_schedule_target a 0 ds f hf

theorem anneal_partition_unbiased {prior : Measure X} [IsProbabilityMeasure prior] (a : AnnealingFamily X prior)
    (hn : 0 < n) (K d : Nat) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂continuousRun (annealSchedule a 0 (annealPartition K d)) (initialPopulation prior) =
    ∫⁻ x, f x ∂temperedMeasure a K := by
  rw [anneal_schedule_unbiased a hn _ f hf,anneal_partition_sum]

/-- The law of production after independent pilot selection. The pilot
law is on the frozen jump size, not on the production population. Each
conditional run starts from an independent prior population. -/
noncomputable def pilotAnnealLaw {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (K : Nat) (pilot : Measure Nat) : Measure (ScaledPopulation X n) :=
  pilot.bind (fun d => continuousRun (annealSchedule a 0 (annealPartition K d)) (initialPopulation prior))

theorem pilot_anneal_probability {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (K : Nat) (pilot : Measure Nat) [IsProbabilityMeasure pilot] :
    IsProbabilityMeasure (pilotAnnealLaw (n := n) a K pilot) := by
  letI := initial_population_probability (n := n) prior
  haveI (d : Nat) : IsProbabilityMeasure (continuousRun (annealSchedule a 0 (annealPartition K d)) (initialPopulation (n := n) prior)) :=
    continuous_run_probability _ _
  constructor
  unfold pilotAnnealLaw
  rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

/-- Mixing fixed schedules selected using independent pilot randomness
preserves the unnormalized expectation. This does not hold for arbitrary
selection based on the production particles. -/
theorem pilot_anneal_unbiased {prior : Measure X} [IsProbabilityMeasure prior] (a : AnnealingFamily X prior)
    (hn : 0 < n) (K : Nat) (pilot : Measure Nat) [IsProbabilityMeasure pilot]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂pilotAnnealLaw a K pilot =
      ∫⁻ x, f x ∂temperedMeasure a K := by
  rw [pilotAnnealLaw,Measure.lintegral_bind (measurable_of_countable _).aemeasurable (scaled_test_measurable f hf).aemeasurable]
  simp_rw [anneal_partition_unbiased a hn K _ f hf]
  simp

theorem pilot_anneal_evidence {prior : Measure X} [IsProbabilityMeasure prior] (a : AnnealingFamily X prior)
    (hn : 0 < n) (K : Nat) (pilot : Measure Nat) [IsProbabilityMeasure pilot] :
    ∫⁻ y : ScaledPopulation X n, y.1 ∂pilotAnnealLaw a K pilot = temperedMeasure a K univ := by
  simpa only [scaledTest,empirical_one hn,mul_one,lintegral_one] using pilot_anneal_unbiased a hn K pilot (fun _ => 1) measurable_const

end AxiomInfer.SMC

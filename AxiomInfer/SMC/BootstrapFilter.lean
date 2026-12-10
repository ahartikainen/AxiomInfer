import AxiomInfer.SMC.NormalizedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- The likelihood of an already observed datum, as a function of its
hidden state. The observations are fixed, not sampled by the filter. -/
structure ObservationPotential (X : Type*) [MeasurableSpace X] where
  weight : X → ℝ≥0∞
  measurableWeight : Measurable weight
  finiteWeight : ∀ x, weight x ≠ ∞

/-- A nonterminal observation, followed by prediction to the next time.
The stage is deliberately weight-then-resample-then-propagate. -/
structure BootstrapLink (X : Type*) [MeasurableSpace X] where
  observation : ObservationPotential X
  transition : Kernel X X
  markovTransition : IsMarkovKernel transition

def BootstrapLink.stage (s : BootstrapLink X) (fallback : Measure X)
    (hf : IsProbabilityMeasure fallback) : ContinuousStage X :=
  ⟨s.observation.weight,s.observation.measurableWeight,s.observation.finiteWeight,
    s.transition,s.markovTransition,fallback,hf⟩

/-- The final observation is weighted and resampled, but is NOT followed
by prediction to a different time. -/
noncomputable def terminalFilterStage (g : ObservationPotential X) (fallback : Measure X)
    (hf : IsProbabilityMeasure fallback) : ContinuousStage X :=
  ⟨g.weight,g.measurableWeight,g.finiteWeight,Kernel.id,inferInstance,fallback,hf⟩

noncomputable def bootstrapSchedule (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (fallback : Measure X) (hf : IsProbabilityMeasure fallback) : List (ContinuousStage X) :=
  links.map (fun s => s.stage fallback hf) ++ [terminalFilterStage last fallback hf]

/-- Forward unnormalized Bayesian update, independent of the particle
algorithm and of its backward test representation. -/
noncomputable def observationUpdate (g : ObservationPotential X) (mu : Measure X) : Measure X :=
  mu.withDensity g.weight

noncomputable def predict (s : BootstrapLink X) (mu : Measure X) : Measure X :=
  (observationUpdate s.observation mu).bind s.transition

noncomputable def filterMeasure (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu : Measure X) : Measure X :=
  match links with
  | [] => observationUpdate last mu
  | s::ss => filterMeasure ss last (predict s mu)

noncomputable def filterEvidence (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu : Measure X) : ℝ≥0∞ := filterMeasure links last mu univ

/-- Normalization is meaningful only for strictly positive finite mass. -/
noncomputable def filterPosterior (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu : Measure X) : Measure X := (filterEvidence links last mu)⁻¹ • filterMeasure links last mu

theorem bootstrap_schedule_length (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (fallback : Measure X) (hf : IsProbabilityMeasure fallback) :
    (bootstrapSchedule links last fallback hf).length = links.length + 1 := by
  simp [bootstrapSchedule]

theorem terminal_filter_test (g : ObservationPotential X) (fallback : Measure X)
    (h : IsProbabilityMeasure fallback) (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    fkTest (terminalFilterStage g fallback h) f x = g.weight x * f x := by
  simp [fkTest,terminalFilterStage,Kernel.id_apply,lintegral_dirac' _ hf]

theorem observation_update_test (g : ObservationPotential X) (mu : Measure X)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂observationUpdate g mu = ∫⁻ x, g.weight x * f x ∂mu :=
  lintegral_withDensity_eq_lintegral_mul mu g.measurableWeight hf

theorem predict_test (s : BootstrapLink X) (mu fallback : Measure X)
    (h : IsProbabilityMeasure fallback) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂predict s mu = ∫⁻ x, fkTest (s.stage fallback h) f x ∂mu := by
  unfold predict
  rw [Measure.lintegral_bind s.transition.measurable.aemeasurable hf.aemeasurable]
  exact observation_update_test s.observation mu (fun a => ∫⁻ y, f y ∂s.transition a)
    ((Measure.measurable_lintegral hf).comp s.transition.measurable)

/-- Forward Bayesian filtering and the SMC backward operator describe
exactly the same unnormalized measure, for every measurable test. -/
theorem filter_measure_backward (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) (h : IsProbabilityMeasure fallback)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂filterMeasure links last mu = ∫⁻ x, fkBackward (bootstrapSchedule links last fallback h) f x ∂mu := by
  induction links generalizing mu with
  | nil =>
    simp only [filterMeasure,bootstrapSchedule,List.map_nil,List.nil_append,fkBackward]
    rw [observation_update_test _ _ _ hf]
    exact lintegral_congr (fun x => (terminal_filter_test last fallback h f hf x).symm)
  | cons s ss ih =>
    rw [filterMeasure, ih (predict s mu)]
    exact predict_test s mu fallback h _ (fk_backward_measurable _ f hf)

theorem filter_evidence_backward (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) (h : IsProbabilityMeasure fallback) :
    filterEvidence links last mu = ∫⁻ x, fkBackward (bootstrapSchedule links last fallback h) (fun _ => 1) x ∂mu := by
  simpa only [filterEvidence,lintegral_one] using filter_measure_backward links last mu fallback h (fun _ => 1) measurable_const

theorem filter_posterior_probability (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu : Measure X) (hz : filterEvidence links last mu ≠ 0) (hfin : filterEvidence links last mu ≠ ∞) :
    IsProbabilityMeasure (filterPosterior links last mu) := by
  constructor
  change ((filterEvidence links last mu)⁻¹ • filterMeasure links last mu) univ = 1
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hz hfin

theorem filter_posterior_test (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu : Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂filterPosterior links last mu =
      (filterEvidence links last mu)⁻¹ * ∫⁻ x, f x ∂filterMeasure links last mu := by
  rw [filterPosterior,lintegral_smul_measure,smul_eq_mul]

/-- The actual terminal population estimator targets the forward filter,
not the predictive law after its last observation. -/
theorem bootstrap_filter_unbiased (hn : 0 < n) (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) [IsProbabilityMeasure mu] (h : IsProbabilityMeasure fallback)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂continuousRun (bootstrapSchedule links last fallback h) (initialPopulation mu) =
      ∫⁻ x, f x ∂filterMeasure links last mu := by
  rw [continuous_run_unbiased hn _ mu f hf,filter_measure_backward links last mu fallback h f hf]

theorem bootstrap_evidence_unbiased (hn : 0 < n) (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) [IsProbabilityMeasure mu] (h : IsProbabilityMeasure fallback) :
    ∫⁻ y : ScaledPopulation X n, y.1 ∂continuousRun (bootstrapSchedule links last fallback h) (initialPopulation mu) =
      filterEvidence links last mu := by
  rw [continuous_evidence_unbiased hn _ mu,filter_evidence_backward links last mu fallback h]

theorem bootstrap_fallback_invariant (hn : 0 < n) (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu a b : Measure X) [IsProbabilityMeasure mu] (ha : IsProbabilityMeasure a) (hb : IsProbabilityMeasure b)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂continuousRun (bootstrapSchedule links last a ha) (initialPopulation mu) =
      ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂continuousRun (bootstrapSchedule links last b hb) (initialPopulation mu) := by
  rw [bootstrap_filter_unbiased hn links last mu a ha f hf,bootstrap_filter_unbiased hn links last mu b hb f hf]

end AxiomInfer.SMC

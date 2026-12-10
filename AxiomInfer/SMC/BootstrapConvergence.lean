import AxiomInfer.SMC.BootstrapFilter

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

variable {X : Type*} [MeasurableSpace X] {n : Nat}

theorem bootstrap_schedule_bound (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (fallback : Measure X) (h : IsProbabilityMeasure fallback) (M : ℝ≥0∞)
    (hb : ∀ s ∈ links, ∀ x, s.observation.weight x ≤ M) (hl : ∀ x, last.weight x ≤ M) :
    ∀ s ∈ bootstrapSchedule links last fallback h, ∀ x, s.potential x ≤ M := by
  intro s hs x
  simp only [bootstrapSchedule,List.mem_append,List.mem_map,List.mem_singleton] at hs
  rcases hs with ⟨l,hm,rfl⟩ | rfl
  · exact hb l hm x
  · exact hl x

/-- The forward unnormalized likelihood is finite under the same bounded
potential hypothesis as the particle variance theorem. -/
theorem filter_evidence_bound (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) [IsProbabilityMeasure mu] (h : IsProbabilityMeasure fallback)
    (M : ℝ≥0∞) (hb : ∀ s ∈ links, ∀ x, s.observation.weight x ≤ M) (hl : ∀ x, last.weight x ≤ M) :
    filterEvidence links last mu ≤ M^(links.length+1) := by
  rw [filter_evidence_backward links last mu fallback h,← bootstrap_schedule_length links last fallback h]
  simpa only [mul_one] using probability_lintegral_le_bound mu _ _
    (fk_backward_le_bound (bootstrapSchedule links last fallback h) (fun _ => 1) M 1
      (fun _ => le_rfl) (bootstrap_schedule_bound links last fallback h M hb hl))

/-- Adding an observation uses the previous filtered measure, followed
by the transition and then the new likelihood. -/
theorem filter_append (links : List (BootstrapLink X)) (s : BootstrapLink X)
    (last : ObservationPotential X) (mu : Measure X) :
    filterMeasure (links ++ [s]) last mu =
      observationUpdate last ((filterMeasure links s.observation mu).bind s.transition) := by
  induction links generalizing mu with
  | nil => rfl
  | cons a as ih => exact ih (predict a mu)

theorem observation_update_scale (g : ObservationPotential X) (mu : Measure X) (c : ℝ≥0∞) :
    observationUpdate g (c • mu) = c • observationUpdate g mu := by
  exact withDensity_smul_measure c g.weight

theorem filter_recover_scale (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu : Measure X) (hz : filterEvidence links last mu ≠ 0) (hfin : filterEvidence links last mu ≠ ∞) :
    filterEvidence links last mu • filterPosterior links last mu = filterMeasure links last mu := by
  rw [filterPosterior,smul_smul,ENNReal.mul_inv_cancel hz hfin,one_smul]

/-- The exact forward prediction from the normalized previous posterior
is a probability measure. -/
theorem filter_predictive_probability (links : List (BootstrapLink X)) (s : BootstrapLink X)
    (mu : Measure X) (hz : filterEvidence links s.observation mu ≠ 0)
    (hfin : filterEvidence links s.observation mu ≠ ∞) :
    IsProbabilityMeasure ((filterPosterior links s.observation mu).bind s.transition) := by
  letI := filter_posterior_probability links s.observation mu hz hfin
  letI := s.markovTransition
  infer_instance

/-- The joint marginal likelihood factors into the previous evidence
and the new conditional observation likelihood. -/
theorem filter_evidence_increment (links : List (BootstrapLink X)) (s : BootstrapLink X)
    (last : ObservationPotential X) (mu : Measure X)
    (hz : filterEvidence links s.observation mu ≠ 0) (hfin : filterEvidence links s.observation mu ≠ ∞) :
    filterEvidence (links ++ [s]) last mu = filterEvidence links s.observation mu *
      ∫⁻ x, last.weight x ∂(filterPosterior links s.observation mu).bind s.transition := by
  let e := filterEvidence links s.observation mu
  let post := filterPosterior links s.observation mu
  have hscale : e • post = filterMeasure links s.observation mu := filter_recover_scale links s.observation mu hz hfin
  calc
    filterEvidence (links ++ [s]) last mu =
        observationUpdate last ((filterMeasure links s.observation mu).bind s.transition) univ := by
      rw [filterEvidence,filter_append]
    _ = observationUpdate last ((e • post).bind s.transition) univ := by rw [hscale]
    _ = e * (∫⁻ x, last.weight x ∂post.bind s.transition) := by
      rw [Measure.bind_smul _ _ s.transition.measurable.aemeasurable,observation_update_scale,Measure.smul_apply,smul_eq_mul]
      simp [observationUpdate,withDensity_apply _ MeasurableSet.univ]

/-- The normalized estimate converges to the FORWARD Bayesian posterior.
Extinction remains in the error event, even with arbitrary fallback draws. -/
theorem bootstrap_normalized_convergence (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) [IsProbabilityMeasure mu] (h : IsProbabilityMeasure fallback)
    (f : X → ℝ≥0∞) (hf : Measurable f) (M B : ℝ≥0∞) (hM : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, f x ≤ B) (hl : ∀ s ∈ links, ∀ x, s.observation.weight x ≤ M)
    (ht : ∀ x, last.weight x ≤ M) (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (filterEvidence links last mu).toReal) :
    Tendsto (fun n : Nat => continuousRun (bootstrapSchedule links last fallback h) (initialPopulation (n := n) mu)
      {y | y.1.toReal = 0 ∨ δ ≤ |(empiricalTest f y.2).toReal - (∫⁻ x, f x ∂filterPosterior links last mu).toReal|}) atTop (𝓝 0) := by
  have he := filter_evidence_backward links last mu fallback h
  have ha := filter_measure_backward links last mu fallback h f hf
  have hp := continuous_normalized_convergence (bootstrapSchedule links last fallback h) mu f hf M B hM hB hb
    (bootstrap_schedule_bound links last fallback h M hl ht) δ hδ (he ▸ hz)
  rw [← he,← ha] at hp
  rw [filter_posterior_test,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv]
  exact hp

/-- Specialization of the multistage Chebyshev bound to the exact forward
marginal likelihood for a sequence of fixed observations. -/
theorem bootstrap_evidence_chebyshev (hn : 0 < n) (links : List (BootstrapLink X)) (last : ObservationPotential X)
    (mu fallback : Measure X) [IsProbabilityMeasure mu] (h : IsProbabilityMeasure fallback)
    (M : ℝ≥0∞) (hM : M ≠ ∞) (hl : ∀ s ∈ links, ∀ x, s.observation.weight x ≤ M)
    (ht : ∀ x, last.weight x ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    continuousRun (bootstrapSchedule links last fallback h) (initialPopulation (n := n) mu)
      {y | δ ≤ |y.1.toReal - (filterEvidence links last mu).toReal|} ≤
      ENNReal.ofReal (runVarianceBound (links.length+1) n M 1 / δ^2) := by
  rw [filter_evidence_backward links last mu fallback h,← bootstrap_schedule_length links last fallback h]
  exact continuous_evidence_chebyshev hn _ mu M hM (bootstrap_schedule_bound links last fallback h M hl ht) δ hδ

end AxiomInfer.SMC

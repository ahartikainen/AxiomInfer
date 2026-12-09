import AxiomInfer.MCMC.RMHMC.DenseConditional
import AxiomInfer.MCMC.RMHMC.DerivativeBlocks

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `admissible` is a property of the ideal branch, NOT whether a bounded
numerical solver happened to finish. Numerical ambiguity remains unresolved. -/
def roundTripDomain {S : Type*} (P : S → S) (A : Set S) : Set S :=
  {x | x ∈ A ∧ P x ∈ A ∧ P (P x) = x}

noncomputable def guardedProposal {S : Type*} (P : S → S) (A : Set S) : S → S := by
  classical
  exact (roundTripDomain P A).piecewise P id

theorem round_trip_closed {S : Type*} (P : S → S) (A : Set S) {x : S}
    (hx : x ∈ roundTripDomain P A) : P x ∈ roundTripDomain P A := by
  change x ∈ A ∧ P x ∈ A ∧ P (P x) = x at hx
  change P x ∈ A ∧ P (P x) ∈ A ∧ P (P (P x)) = P x
  exact ⟨hx.2.1,hx.2.2.symm ▸ hx.1,congrArg P hx.2.2⟩

theorem round_trip_injective {S : Type*} (P : S → S) (A : Set S) : Set.InjOn P (roundTripDomain P A) := by
  intro x hx y hy h
  change x ∈ A ∧ P x ∈ A ∧ P (P x) = x at hx
  change y ∈ A ∧ P y ∈ A ∧ P (P y) = y at hy
  exact hx.2.2.symm.trans ((congrArg P h).trans hy.2.2)

theorem round_trip_image {S : Type*} (P : S → S) (A : Set S) : P '' roundTripDomain P A = roundTripDomain P A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact round_trip_closed P A hy
  · intro hx
    exact ⟨P x,round_trip_closed P A hx,hx.2.2⟩

theorem guarded_proposal_mem {S : Type*} (P : S → S) (A : Set S) {x : S}
    (hx : x ∈ roundTripDomain P A) : guardedProposal P A x = P x := by
  classical
  simp [guardedProposal,Set.piecewise,hx]

theorem guarded_proposal_not_mem {S : Type*} (P : S → S) (A : Set S) {x : S}
    (hx : x ∉ roundTripDomain P A) : guardedProposal P A x = x := by
  classical
  simp [guardedProposal,Set.piecewise,hx]

theorem guarded_proposal_involutive {S : Type*} (P : S → S) (A : Set S) : Function.Involutive (guardedProposal P A) := by
  intro x
  by_cases hx : x ∈ roundTripDomain P A
  · rw [guarded_proposal_mem P A hx,guarded_proposal_mem P A (round_trip_closed P A hx)]
    exact hx.2.2
  · rw [guarded_proposal_not_mem P A hx,guarded_proposal_not_mem P A hx]

theorem round_trip_measurable {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (P : S → S) (A : Set S) (hP : Measurable P) (hA : MeasurableSet A) : MeasurableSet (roundTripDomain P A) := by
  change MeasurableSet (A ∩ ((P ⁻¹' A) ∩ {x | P (P x) = x}))
  exact hA.inter ((hP hA).inter (measurableSet_eq_fun (hP.comp hP) measurable_id))

theorem guarded_proposal_measurable {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (P : S → S) (A : Set S) (hP : Measurable P) (hA : MeasurableSet A) : Measurable (guardedProposal P A) := by
  classical
  exact hP.piecewise (round_trip_measurable P A hP hA) measurable_id

/-- The selected branch need not be globally bijective or differentiable.
Unit absolute Jacobian on the admitted region suffices. -/
theorem guarded_proposal_preserves_volume {d : Nat} (P : Phase (Vec d) → Phase (Vec d))
    (A : Set (Phase (Vec d))) (hP : Measurable P) (hA : MeasurableSet A)
    (D : Phase (Vec d) → PhaseDerivative d)
    (hd : ∀ z ∈ roundTripDomain P A, HasFDerivWithinAt P (D z) (roundTripDomain P A) z)
    (hdet : ∀ z ∈ roundTripDomain P A, |(D z).det| = 1) :
    MeasurePreserving (guardedProposal P A) ((volume : Measure (Vec d)).prod volume)
      ((volume : Measure (Vec d)).prod volume) := by
  let μ : Measure (Phase (Vec d)) := (volume : Measure (Vec d)).prod volume
  let S := roundTripDomain P A
  have hS : MeasurableSet S := round_trip_measurable P A hP hA
  have hg := guarded_proposal_measurable P A hP hA
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar μ hS.nullMeasurableSet hd (round_trip_injective P A)
  have he : (fun z => ENNReal.ofReal |(D z).det|) =ᵐ[μ.restrict S] (1 : Phase (Vec d) → ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (μ := μ) hS] with z hz
    simp [hdet z hz]
  rw [withDensity_congr_ae he,withDensity_one,round_trip_image P A] at hmap
  have h1 : Measure.map (guardedProposal P A) (μ.restrict S) = μ.restrict S := by
    rw [Measure.map_congr (f := guardedProposal P A) (g := P) (by
      filter_upwards [ae_restrict_mem (μ := μ) hS] with x hx
      exact guarded_proposal_mem P A hx)]
    exact hmap
  have h2 : Measure.map (guardedProposal P A) (μ.restrict Sᶜ) = μ.restrict Sᶜ := by
    rw [Measure.map_congr (f := guardedProposal P A) (g := id) (by
      filter_upwards [ae_restrict_mem (μ := μ) hS.compl] with x hx
      exact guarded_proposal_not_mem P A hx),Measure.map_id]
  refine ⟨hg,?_⟩
  change Measure.map (guardedProposal P A) μ = μ
  calc
    _ = Measure.map (guardedProposal P A) (μ.restrict S + μ.restrict Sᶜ) := by rw [Measure.restrict_add_restrict_compl hS]
    _ = μ.restrict S + μ.restrict Sᶜ := by rw [Measure.map_add _ _ hg,h1,h2]
    _ = μ := Measure.restrict_add_restrict_compl hS

/-- Guarded phase invariance needs no globally unique implicit roots. -/
theorem guarded_phase_invariant {d : Nat} (P : Phase (Vec d) → Phase (Vec d))
    (A : Set (Phase (Vec d))) (hP : Measurable P) (hA : MeasurableSet A)
    (D : Phase (Vec d) → PhaseDerivative d)
    (hd : ∀ z ∈ roundTripDomain P A, HasFDerivWithinAt P (D z) (roundTripDomain P A) z)
    (hdet : ∀ z ∈ roundTripDomain P A, |(D z).det| = 1)
    (H : Phase (Vec d) → ℝ) (hH : Measurable H) (c : ℝ) :
    (Continuous.involutiveMH (boltzmannWeight H c) (boltzmann_measurable H hH c)
      (guardedProposal P A) (guarded_proposal_measurable P A hP hA)).Invariant
      (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight H c)) := by
  apply Continuous.involutive_mh_invariant _ _ _ (boltzmann_finite _ _)
  · exact guarded_proposal_preserves_volume P A hP hA D hd hdet
  · exact guarded_proposal_involutive P A

/-- Dense position-dependent refresh and guarded phase correction, with
the actual normalized conditional Gaussian joint density. -/
theorem guarded_dense_position_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (alpha : ℝ) (ha : 0 < alpha) (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)]
    (P : Phase (Vec d) → Phase (Vec d)) (A : Set (Phase (Vec d))) (hP : Measurable P) (hA : MeasurableSet A)
    (D : Phase (Vec d) → PhaseDerivative d)
    (hd : ∀ z ∈ roundTripDomain P A, HasFDerivWithinAt P (D z) (roundTripDomain P A) z)
    (hdet : ∀ z ∈ roundTripDomain P A, |(D z).det| = 1)
    (he : Measurable (energy model (denseSoftAbsOps alpha B lambda))) :
    (conditionalPositionKernel (denseMomentumKernel alpha ha B lambda)
      (Continuous.involutiveMH (boltzmannWeight (energy model (denseSoftAbsOps alpha B lambda)) (c*gaussianPhaseConstant d))
        (boltzmann_measurable _ he _) (guardedProposal P A) (guarded_proposal_measurable P A hP hA))).Invariant (targetLaw model c) := by
  letI := dense_momentum_kernel_markov alpha ha B lambda hB hl
  apply conditional_position_invariant
  rw [dense_joint_law model hm alpha ha B lambda hB hl c hc]
  exact guarded_phase_invariant P A hP hA D hd hdet _ he _

end AxiomInfer.RMHMC

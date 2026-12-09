import AxiomInfer.MCMC.HMC.Volume
import AxiomInfer.Probability.InvolutiveMH
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace AxiomInfer.HMC

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

/-- A scaled Boltzmann density. The real scale is finite by construction.
For a probability density, normalization and positivity are separate premises. -/
noncomputable def boltzmannWeight {S : Type*} (E : S → ℝ) (c : ℝ) (x : S) : ℝ≥0∞ :=
  ENNReal.ofReal (c * Real.exp (- E x))

theorem boltzmann_measurable {S : Type*} [MeasurableSpace S]
    (E : S → ℝ) (hE : Measurable E) (c : ℝ) : Measurable (boltzmannWeight E c) :=
  (measurable_const.mul hE.neg.exp).ennreal_ofReal

theorem boltzmann_finite {S : Type*} (E : S → ℝ) (c : ℝ) (x : S) :
    boltzmannWeight E c x ≠ ∞ := ENNReal.ofReal_ne_top

/-- The probability-domain Metropolis ratio is exactly the log-domain
acceptance rule. No exponential rounding or log-uniform RNG is modeled. -/
theorem boltzmann_acceptance_log {S : Type*} (E : S → ℝ) (c : ℝ) (hc : 0 < c)
    (T : S → S) (x : S) :
    Continuous.involutiveAcceptance (boltzmannWeight E c) T x =
      ENNReal.ofReal (Real.exp (logAcceptance (E x) (E (T x)))) := by
  unfold Continuous.involutiveAcceptance boltzmannWeight logAcceptance
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hc (Real.exp_pos _))]
  have he : c * Real.exp (- E (T x)) / (c * Real.exp (- E x)) =
      Real.exp (E x - E (T x)) := by
    rw [Real.exp_sub]
    rw [Real.exp_neg, Real.exp_neg]
    field_simp [hc.ne', Real.exp_ne_zero]
  rw [he, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 1
  by_cases h : E x - E (T x) ≤ 0
  · rw [min_eq_right (Real.exp_le_one_iff.mpr h), min_eq_right h]
  · rw [min_eq_left (Real.one_le_exp_iff.mpr (le_of_lt (lt_of_not_ge h))),
      min_eq_left (le_of_lt (lt_of_not_ge h)), Real.exp_zero]

theorem energy_measurable {d : Nat} (model : Model d) (velocity : Vec d → Vec d)
    (hm : Measurable model.logDensity) (hv : Measurable velocity) :
    Measurable (energy model velocity) := by
  have hk : Measurable (fun p : Vec d => dot p (velocity p)) := by
    unfold dot
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hv)
  unfold energy
  exact (hm.comp measurable_fst).neg.add ((hk.comp measurable_snd).div measurable_const)

/-- The phase-space Metropolis-corrected leapfrog transition, using the
actual Hamiltonian energy in the acceptance probability. -/
noncomputable def phaseKernel {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (c : ℝ) : Kernel (Phase (Vec d)) (Phase (Vec d)) :=
  Continuous.involutiveMH (boltzmannWeight (energy model velocity) c)
    (boltzmann_measurable _ (energy_measurable model velocity hm hv) c)
    (trajectoryProposal eps steps grad velocity)
    (trajectory_preserves_volume eps steps grad velocity hg hv).measurable

theorem phase_kernel_markov {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (c : ℝ) :
    IsMarkovKernel (phaseKernel model hm grad velocity hg hv eps steps c) :=
  Continuous.involutive_mh_markov _ _ _ _

theorem phase_kernel_reversible {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (odd : ∀ p, velocity (-p) = -velocity p) (eps : ℝ) (steps : Nat) (c : ℝ) :
    (phaseKernel model hm grad velocity hg hv eps steps c).IsReversible
      (((volume : Measure (Vec d)).prod volume).withDensity
        (boltzmannWeight (energy model velocity) c)) := by
  apply Continuous.involutive_mh_reversible
  · exact boltzmann_finite _ _
  · exact trajectory_preserves_volume eps steps grad velocity hg hv
  · exact trajectory_involutive eps steps grad velocity odd

theorem phase_kernel_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (odd : ∀ p, velocity (-p) = -velocity p) (eps : ℝ) (steps : Nat) (c : ℝ) :
    (phaseKernel model hm grad velocity hg hv eps steps c).Invariant
      (((volume : Measure (Vec d)).prod volume).withDensity
        (boltzmannWeight (energy model velocity) c)) := by
  letI : IsMarkovKernel (phaseKernel model hm grad velocity hg hv eps steps c) :=
    phase_kernel_markov model hm grad velocity hg hv eps steps c
  exact (phase_kernel_reversible model hm grad velocity hg hv odd eps steps c).invariant

/-- Lift a position to a phase point by drawing independent momentum. -/
noncomputable def refreshMomentum {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (η : Measure P) : Kernel S (S × P) := Kernel.id ×ₖ Kernel.const S η

theorem refresh_product {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (π : Measure S) (η : Measure P) [SFinite π] [SFinite η] :
    π.bind (refreshMomentum η) = π.prod η := by
  change (Kernel.id ×ₖ Kernel.const S η) ∘ₘ π = π.prod η
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]

/-- Refresh momentum, apply a phase-space Markov transition, then discard
momentum. This construction keeps momentum refresh in the actual kernel. -/
noncomputable def positionKernel {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (η : Measure P) (K : Kernel (S × P) (S × P)) : Kernel S S :=
  (Kernel.deterministic Prod.fst measurable_fst).comp (K.comp (refreshMomentum η))

theorem position_kernel_markov {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (η : Measure P) [IsProbabilityMeasure η] (K : Kernel (S × P) (S × P))
    [IsMarkovKernel K] : IsMarkovKernel (positionKernel η K) := by
  unfold positionKernel refreshMomentum
  infer_instance

theorem position_kernel_invariant {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (π : Measure S) (η : Measure P) [SFinite π] [IsProbabilityMeasure η]
    (K : Kernel (S × P) (S × P)) (hK : K.Invariant (π.prod η)) :
    (positionKernel η K).Invariant π := by
  change ((Kernel.deterministic Prod.fst measurable_fst).comp
    (K.comp (refreshMomentum η))) ∘ₘ π = π
  rw [← Measure.comp_assoc, ← Measure.comp_assoc]
  change (Kernel.deterministic Prod.fst measurable_fst) ∘ₘ (K ∘ₘ (π.bind (refreshMomentum η))) = π
  rw [refresh_product π η, hK.def, Measure.deterministic_comp_eq_map, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- The actual position transition integrates over the fresh momentum law. -/
theorem position_kernel_apply {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (η : Measure P) [IsProbabilityMeasure η] (K : Kernel (S × P) (S × P))
    (q : S) (B : Set S) (hB : MeasurableSet B) :
    positionKernel η K q B = ∫⁻ p, K (q, p) (Prod.fst ⁻¹' B) ∂η := by
  unfold positionKernel
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ measurable_fst _ hB,
    Kernel.comp_apply' _ _ _ (measurable_fst hB)]
  unfold refreshMomentum
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    lintegral_map (K.measurable_coe (measurable_fst hB)) measurable_prodMk_left]

/-- Position-space detailed balance follows from phase-space detailed
balance, because both flux events are lifted to the same phase space. -/
theorem position_kernel_reversible {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (π : Measure S) (η : Measure P) [SFinite π] [IsProbabilityMeasure η]
    (K : Kernel (S × P) (S × P)) (hK : K.IsReversible (π.prod η)) :
    (positionKernel η K).IsReversible π := by
  intro A B hA hB
  have hflow (C D : Set S) (hC : MeasurableSet C) (hD : MeasurableSet D) :
      (∫⁻ q in C, positionKernel η K q D ∂π) =
        ∫⁻ z in Prod.fst ⁻¹' C, K z (Prod.fst ⁻¹' D) ∂π.prod η := by
    simp_rw [position_kernel_apply η K _ D hD]
    have he : Prod.fst ⁻¹' C = C ×ˢ (Set.univ : Set P) := by ext z; simp
    rw [he, ← Measure.restrict_prod_eq_prod_univ,
      MeasureTheory.lintegral_prod _ (K.measurable_coe (measurable_fst hD)).aemeasurable]
  rw [hflow A B hA hB, hflow B A hB hA]
  exact hK (measurable_fst hA) (measurable_fst hB)

/-- Product of normalized position and momentum Boltzmann laws has the
joint Boltzmann density for the separable Hamiltonian. -/
theorem boltzmann_product {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (μ : Measure S) (ν : Measure P) [SFinite ν]
    (U : S → ℝ) (V : P → ℝ) (hU : Measurable U) (hV : Measurable V)
    (cU cV : ℝ) (hcU : 0 ≤ cU) :
    (μ.withDensity (boltzmannWeight U cU)).prod (ν.withDensity (boltzmannWeight V cV)) =
      (μ.prod ν).withDensity (boltzmannWeight (fun z => U z.1 + V z.2) (cU*cV)) := by
  rw [prod_withDensity (boltzmann_measurable U hU cU) (boltzmann_measurable V hV cV)]
  congr 1
  funext z
  unfold boltzmannWeight
  rw [← ENNReal.ofReal_mul (mul_nonneg hcU (Real.exp_pos _).le), neg_add, Real.exp_add]
  congr 1
  ring

/-- Normalized position law induced by the log-density model. -/
noncomputable def targetLaw {d : Nat} (model : Model d) (cQ : ℝ) : Measure (Vec d) :=
  volume.withDensity (boltzmannWeight (fun q => -model.logDensity q) cQ)

/-- The momentum law for the stated kinetic energy. A positive-definite
mass gives a Gaussian, but that identification is a separate theorem. -/
noncomputable def momentumLaw {d : Nat} (velocity : Vec d → Vec d) (cP : ℝ) : Measure (Vec d) :=
  volume.withDensity (boltzmannWeight (fun p => dot p (velocity p) / 2) cP)

theorem kinetic_measurable {d : Nat} (velocity : Vec d → Vec d) (hv : Measurable velocity) :
    Measurable (fun p => dot p (velocity p) / 2) := by
  unfold dot
  exact (Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hv)).div measurable_const

theorem phase_law_factor {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (velocity : Vec d → Vec d) (hv : Measurable velocity) (cQ cP : ℝ) (hcQ : 0 ≤ cQ) :
    (targetLaw model cQ).prod (momentumLaw velocity cP) =
      ((volume : Measure (Vec d)).prod volume).withDensity
        (boltzmannWeight (energy model velocity) (cQ*cP)) :=
  boltzmann_product volume volume _ _ hm.neg (kinetic_measurable velocity hv) cQ cP hcQ

/-- Complete exact fixed-length position-space HMC kernel. The conditional
momentum measure is an independent draw from the stated kinetic law. -/
noncomputable def hmcKernel {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (cQ cP : ℝ) : Kernel (Vec d) (Vec d) :=
  positionKernel (momentumLaw velocity cP)
    (phaseKernel model hm grad velocity hg hv eps steps (cQ*cP))

theorem hmc_kernel_markov {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (cQ cP : ℝ) [IsProbabilityMeasure (momentumLaw velocity cP)] :
    IsMarkovKernel (hmcKernel model hm grad velocity hg hv eps steps cQ cP) := by
  letI : IsMarkovKernel (phaseKernel model hm grad velocity hg hv eps steps (cQ*cP)) :=
    phase_kernel_markov model hm grad velocity hg hv eps steps (cQ*cP)
  exact position_kernel_markov _ _

/-- Exact HMC satisfies detailed balance for its actual position kernel
under explicitly normalized position/momentum laws and odd velocity. -/
theorem hmc_kernel_reversible {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (odd : ∀ p, velocity (-p) = -velocity p) (eps : ℝ) (steps : Nat)
    (cQ cP : ℝ) (hcQ : 0 ≤ cQ) [IsProbabilityMeasure (targetLaw model cQ)]
    [IsProbabilityMeasure (momentumLaw velocity cP)] :
    (hmcKernel model hm grad velocity hg hv eps steps cQ cP).IsReversible (targetLaw model cQ) := by
  apply position_kernel_reversible
  rw [phase_law_factor model hm velocity hv cQ cP hcQ]
  exact phase_kernel_reversible model hm grad velocity hg hv odd eps steps (cQ*cP)

/-- Exact HMC leaves the intended target probability measure invariant. No
floating-point claim or ergodicity claim follows from this theorem alone. -/
theorem hmc_kernel_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (odd : ∀ p, velocity (-p) = -velocity p) (eps : ℝ) (steps : Nat)
    (cQ cP : ℝ) (hcQ : 0 ≤ cQ) [IsProbabilityMeasure (targetLaw model cQ)]
    [IsProbabilityMeasure (momentumLaw velocity cP)] :
    (hmcKernel model hm grad velocity hg hv eps steps cQ cP).Invariant (targetLaw model cQ) := by
  letI : IsMarkovKernel (hmcKernel model hm grad velocity hg hv eps steps cQ cP) :=
    hmc_kernel_markov model hm grad velocity hg hv eps steps cQ cP
  exact (hmc_kernel_reversible model hm grad velocity hg hv odd eps steps cQ cP hcQ).invariant

end AxiomInfer.HMC

import AxiomInfer.MCMC.HMC.GeneratedKernel

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.HMC

open MeasureTheory ProbabilityTheory AxiomInfer.Probability Set
open scoped ENNReal NNReal ProbabilityTheory

/-- The probability of actual Gaussian retry exhaustion decays
geometrically; this is not a bound on numerical certification failures. -/
theorem retry_success_complement (n : Nat) : retrySuccess n + (1-gaussianSuccessMass)^n = 1 := by
  induction n with
  | zero => simp [retrySuccess]
  | succ n ih =>
    rw [retrySuccess,pow_succ',add_assoc,← mul_add,ih,mul_one,add_tsub_cancel_of_le gaussian_success_le_one]

theorem retry_success_pow_le_one (n d : Nat) : retrySuccess n ^ d ≤ 1 := by
  exact pow_le_one₀ zero_le (retry_success_le_one n)

abbrev RetryStream (d n : Nat) := Fin d → Fin n → TrialPair

noncomputable def retryStreamLaw (d n : Nat) : Measure (RetryStream d n) :=
  Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin n => trialLaw))

noncomputable def allGaussianSuccess (d n : Nat) : Set (RetryStream d n) :=
  jointRetryEvent (fun _ : Fin d => univ)

theorem all_gaussian_success_measurable (d n : Nat) : MeasurableSet (allGaussianSuccess d n) :=
  MeasurableSet.univ_pi (fun _ => retry_event_measurable n univ MeasurableSet.univ)

theorem all_gaussian_success_mass (d n : Nat) : retryStreamLaw d n (allGaussianSuccess d n) = retrySuccess n ^ d := by
  unfold retryStreamLaw allGaussianSuccess
  rw [joint_retry_event_mass _ (fun _ => MeasurableSet.univ)]
  simp

noncomputable def pairMomentum {d n : Nat} (m : DiagonalMass d) (r : RetryStream d n) : Vec d :=
  scaleGaussian m.variance (fun i => firstGaussianValue n (r i))

theorem pair_momentum_measurable {d n : Nat} (m : DiagonalMass d) : Measurable (pairMomentum (n := n) m) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.mul ((first_value_measurable n).comp (measurable_pi_apply i))

theorem success_pair_momentum_law {d n : Nat} (m : DiagonalMass d) :
    (successVectorSource d n).map (pairMomentum (n := n) m) =
      (retrySuccess n ^ d) • momentumLaw (diagonalVelocity m) (diagonalNormalizer m) := by
  have hfirst : Measurable (fun (r : RetryStream d n) i => firstGaussianValue n (r i)) :=
    Measurable.of_eval fun i => (first_value_measurable n).comp (measurable_pi_apply i)
  have hscale : Measurable (scaleGaussian m.variance) :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  change (successVectorSource d n).map (scaleGaussian m.variance ∘ (fun (r : RetryStream d n) i => firstGaussianValue n (r i))) = _
  rw [← Measure.map_map hscale hfirst,joint_gaussian_success_law,Measure.map_smul,generated_momentum_law]
  exact hscale.aemeasurable

/-- Exact stochastic reference including the genuine exhaustion branch.
The retry budget is fixed, independent of the current position. -/
noncomputable def cappedPairPosition {d n : Nat} (model : Model d) (grad : Vec d → Vec d)
    (m : DiagonalMass d) (eps : ℝ) (steps : Nat) (q : Vec d) (r : RetryStream d n × ℝ) : Vec d := by
  classical
  exact if r.1 ∈ allGaussianSuccess d n then
    uniformPosition model grad (diagonalVelocity m) eps steps q (pairMomentum m r.1,r.2)
  else q

theorem capped_pair_position_measurable {d n : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d)
    (eps : ℝ) (steps : Nat) (q : Vec d) : Measurable (cappedPairPosition (n := n) model grad m eps steps q) := by
  classical
  have h := uniform_position_measurable model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m) eps steps q
  exact (h.comp (((pair_momentum_measurable (n := n) m).comp measurable_fst).prodMk measurable_snd)).ite
    ((all_gaussian_success_measurable d n).preimage measurable_fst) measurable_const

/-- The actual capped independent-trial reference has exactly the lazy HMC
kernel: no Gaussian bias is introduced by finite retry exhaustion. -/
theorem capped_pair_position_law {d n : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d)
    (eps : ℝ) (steps : Nat) (cQ : ℝ) (hcQ : 0 < cQ) (q : Vec d) :
    ((retryStreamLaw d n).prod openUniform).map (cappedPairPosition (n := n) model grad m eps steps q) =
      lazyKernel (hmcKernel model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m)
        eps steps cQ (diagonalNormalizer m)) (retrySuccess n ^ d) q := by
  classical
  letI := open_uniform_probability
  letI : IsProbabilityMeasure (retryStreamLaw d n) := by unfold retryStreamLaw; infer_instance
  letI := diagonal_momentum_probability m
  let μ := (retryStreamLaw d n).prod openUniform
  let A : Set (RetryStream d n × ℝ) := Prod.fst ⁻¹' allGaussianSuccess d n
  let f := cappedPairPosition (n := n) model grad m eps steps q
  let g := uniformPosition model grad (diagonalVelocity m) eps steps q
  let T : RetryStream d n × ℝ → Vec d × ℝ := Prod.map (pairMomentum m) id
  have hA : MeasurableSet A := (all_gaussian_success_measurable d n).preimage measurable_fst
  have hf := capped_pair_position_measurable (n := n) model hm grad hg m eps steps q
  have hg' := uniform_position_measurable model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m) eps steps q
  have hT : Measurable T := ((pair_momentum_measurable (n := n) m).comp measurable_fst).prodMk measurable_snd
  have he1 : f =ᵐ[μ.restrict A] g ∘ T := by
    filter_upwards [ae_restrict_mem (μ := μ) hA] with r hr
    exact if_pos hr
  have he2 : f =ᵐ[μ.restrict Aᶜ] fun _ => q := by
    filter_upwards [ae_restrict_mem (μ := μ) hA.compl] with r hr
    exact if_neg hr
  have hs : μ.restrict A = (successVectorSource d n).prod openUniform := by
    unfold μ A
    have he : Prod.fst ⁻¹' allGaussianSuccess d n = allGaussianSuccess d n ×ˢ (univ : Set ℝ) := by ext z; simp
    rw [he,← Measure.restrict_prod_eq_prod_univ]
    rfl
  have hAmass : μ A = retrySuccess n ^ d := by
    unfold μ A
    have he : Prod.fst ⁻¹' allGaussianSuccess d n = allGaussianSuccess d n ×ˢ (univ : Set ℝ) := by ext z; simp
    rw [he,Measure.prod_prod,measure_univ,mul_one,all_gaussian_success_mass]
  change μ.map f = _
  have hsplit : μ.map f = (μ.restrict A).map f + (μ.restrict Aᶜ).map f := by
    rw [← Measure.map_add _ _ hf,Measure.restrict_add_restrict_compl hA]
  rw [hsplit,Measure.map_congr he1,Measure.map_congr he2,← Measure.map_map hg' hT,hs]
  have hmap : ((successVectorSource d n).prod openUniform).map T =
      ((retrySuccess n ^ d) • momentumLaw (diagonalVelocity m) (diagonalNormalizer m)).prod openUniform := by
    unfold T
    rw [← Measure.map_prod_map _ _ (pair_momentum_measurable (n := n) m) measurable_id,
      success_pair_momentum_law,Measure.map_id]
  rw [hmap,Measure.prod_smul_left,Measure.map_smul _ hg'.aemeasurable,reference_uniform_position_law model hm grad _ hg
    (diagonal_velocity_measurable m) eps steps cQ _ hcQ (diagonal_normalizer_positive m),Measure.map_const,
    Measure.restrict_apply_univ,measure_compl hA (measure_ne_top μ _),measure_univ,hAmass]
  rfl

theorem capped_hmc_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d)
    (eps : ℝ) (steps : Nat) (cQ : ℝ) (hcQ : 0 < cQ) (n : Nat)
    [IsProbabilityMeasure (targetLaw model cQ)] :
    (lazyKernel (hmcKernel model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m)
      eps steps cQ (diagonalNormalizer m)) (retrySuccess n ^ d)).Invariant (targetLaw model cQ) :=
  lazy_kernel_invariant _ _ (diagonal_hmc_invariant model hm grad hg m eps steps cQ hcQ.le) _ (retry_success_pow_le_one n d)

end AxiomInfer.HMC

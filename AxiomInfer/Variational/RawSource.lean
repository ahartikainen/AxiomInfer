import AxiomInfer.Probability.GaussianVector

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.Variational
open AxiomInfer.Probability AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- The fair sign and the two independent (0,1] uniforms used by the
executable rejection sampler. This is a mathematical source, not a PRNG. -/
abbrev RawTrial := (Bool × ℝ) × ℝ

noncomputable def fairSignLaw : Measure Bool :=
  (1/2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance fairSignProbability : IsProbabilityMeasure fairSignLaw := by
  constructor
  simp only [fairSignLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)

noncomputable def rawTrialLaw : Measure RawTrial :=
  (fairSignLaw.prod openUniform).prod openUniform

instance rawTrialProbability : IsProbabilityMeasure rawTrialLaw := by
  letI := open_uniform_probability
  unfold rawTrialLaw
  infer_instance

noncomputable def signedProposal (x : Bool × ℝ) : ℝ := laplaceDraw x.1 x.2

noncomputable def rawTrialPair (x : RawTrial) : TrialPair := (signedProposal x.1, x.2)

def rawDraw (x : RawTrial) : GaussianDraw ℝ := ⟨x.1.1,x.1.2,x.2⟩

theorem signed_proposal_measurable : Measurable signedProposal := by
  unfold signedProposal laplaceDraw
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (exponential_draw_measurable.comp measurable_snd).neg
    (exponential_draw_measurable.comp measurable_snd)

theorem signed_proposal_law : (fairSignLaw.prod openUniform).map signedProposal = laplaceLaw := by
  letI := open_uniform_probability
  rw [fairSignLaw, Measure.prod_smul_left, Measure.add_prod, Measure.map_smul _ signed_proposal_measurable.aemeasurable,
    Measure.map_add _ _ signed_proposal_measurable, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map signed_proposal_measurable measurable_prodMk_left,
    Measure.map_map signed_proposal_measurable measurable_prodMk_left]
  exact laplace_draw_law

theorem raw_trial_pair_measurable : Measurable rawTrialPair :=
  (signed_proposal_measurable.comp measurable_fst).prodMk measurable_snd

theorem raw_trial_pair_law : rawTrialLaw.map rawTrialPair = trialLaw := by
  letI := open_uniform_probability
  change ((fairSignLaw.prod openUniform).prod openUniform).map (Prod.map signedProposal id) = laplaceLaw.prod openUniform
  rw [← Measure.map_prod_map _ _ signed_proposal_measurable measurable_id, signed_proposal_law, Measure.map_id]

theorem raw_trial_valid_ae : ∀ᵐ x ∂rawTrialLaw, x.1.2 ∈ Ioc (0 : ℝ) 1 ∧ x.2 ∈ Ioc (0 : ℝ) 1 := by
  letI := open_uniform_probability
  have hu : ∀ᵐ u ∂openUniform, u ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hp : ∀ᵐ x ∂fairSignLaw.prod openUniform, x.2 ∈ Ioc (0 : ℝ) 1 :=
    (measurePreserving_snd (μ := fairSignLaw) (ν := openUniform)).quasiMeasurePreserving.ae hu
  have h1 : ∀ᵐ x ∂rawTrialLaw, x.1.2 ∈ Ioc (0 : ℝ) 1 :=
    (measurePreserving_fst (μ := fairSignLaw.prod openUniform) (ν := openUniform)).quasiMeasurePreserving.ae hp
  have h2 : ∀ᵐ x ∂rawTrialLaw, x.2 ∈ Ioc (0 : ℝ) 1 :=
    (measurePreserving_snd (μ := fairSignLaw.prod openUniform) (ν := openUniform)).quasiMeasurePreserving.ae hu
  filter_upwards [h1,h2] with x hx hy
  exact ⟨hx,hy⟩

abbrev RawBatch (n d t : Nat) := Fin n → Fin d → Fin t → RawTrial
abbrev PairBatch (n d t : Nat) := Fin n → Fin d → Fin t → TrialPair

noncomputable def rawBatchLaw (n d t : Nat) : Measure (RawBatch n d t) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw)))

noncomputable def pairBatchLaw (n d t : Nat) : Measure (PairBatch n d t) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => trialLaw)))

noncomputable def rawBatchPairs {n d t : Nat} (x : RawBatch n d t) : PairBatch n d t :=
  fun j i k => rawTrialPair (x j i k)

theorem raw_batch_pairs_measurable (n d t : Nat) : Measurable (rawBatchPairs (n := n) (d := d) (t := t)) := by
  apply Measurable.of_eval; intro j
  apply Measurable.of_eval; intro i
  apply Measurable.of_eval; intro k
  exact raw_trial_pair_measurable.comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp (measurable_pi_apply j)))

theorem raw_batch_pairs_law (n d t : Nat) : (rawBatchLaw n d t).map rawBatchPairs = pairBatchLaw n d t := by
  have h1 : (Measure.pi (fun _ : Fin t => rawTrialLaw)).map (fun x k => rawTrialPair (x k)) =
      Measure.pi (fun _ : Fin t => trialLaw) := by
    letI : SigmaFinite (rawTrialLaw.map rawTrialPair) := by rw [raw_trial_pair_law]; infer_instance
    rw [Measure.pi_map_pi (f := fun _ => rawTrialPair) (fun _ => raw_trial_pair_measurable.aemeasurable)]
    simp_rw [raw_trial_pair_law]
  have hm1 : Measurable (fun (x : Fin t → RawTrial) k => rawTrialPair (x k)) :=
    Measurable.of_eval (fun k => raw_trial_pair_measurable.comp (measurable_pi_apply k))
  have h2 : (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw))).map
      (fun x i k => rawTrialPair (x i k)) = Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => trialLaw)) := by
    letI : SigmaFinite ((Measure.pi (fun _ : Fin t => rawTrialLaw)).map (fun x k => rawTrialPair (x k))) := by
      rw [h1]; infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw))
      (f := fun _ x k => rawTrialPair (x k)) (fun _ => hm1.aemeasurable)]
    simp_rw [h1]
  have hm2 : Measurable (fun (x : Fin d → Fin t → RawTrial) i k => rawTrialPair (x i k)) :=
    Measurable.of_eval (fun i => hm1.comp (measurable_pi_apply i))
  letI : SigmaFinite ((Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw))).map
      (fun x i k => rawTrialPair (x i k))) := by rw [h2]; infer_instance
  unfold rawBatchLaw rawBatchPairs pairBatchLaw
  rw [Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw)))
    (f := fun _ x i k => rawTrialPair (x i k)) (fun _ => hm2.aemeasurable)]
  simp_rw [h2]

theorem raw_batch_valid_ae (n d t : Nat) : ∀ᵐ x ∂rawBatchLaw n d t,
    ∀ j i k, (x j i k).1.2 ∈ Ioc (0 : ℝ) 1 ∧ (x j i k).2 ∈ Ioc (0 : ℝ) 1 := by
  unfold rawBatchLaw
  have h1 : ∀ᵐ x ∂Measure.pi (fun _ : Fin t => rawTrialLaw), ∀ k, (x k).1.2 ∈ Ioc (0 : ℝ) 1 ∧ (x k).2 ∈ Ioc (0 : ℝ) 1 :=
    ae_all_iff.2 (fun k => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin t => rawTrialLaw) (i := k)).eventually raw_trial_valid_ae)
  have h2 : ∀ᵐ x ∂Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw)),
      ∀ i k, (x i k).1.2 ∈ Ioc (0 : ℝ) 1 ∧ (x i k).2 ∈ Ioc (0 : ℝ) 1 :=
    ae_all_iff.2 (fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw)) (i := i)).eventually h1)
  exact ae_all_iff.2 (fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin t => rawTrialLaw))) (i := j)).eventually h2)

end AxiomInfer.Variational

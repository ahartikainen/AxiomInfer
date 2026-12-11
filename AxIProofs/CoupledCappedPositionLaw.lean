import AxiomInfer.MCMC.RMHMC.CoupledInvariant
import AxiomInfer.MCMC.RMHMC.GuardedRefresh
import AxIProofs.CoupledCappedLawDefinitions
import AxIProofs.CoupledPairMomentumMeasurable
import AxIProofs.CoupledCappedPositionMeasurable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The capped source yields exactly a lazy mixture of the actual model's
invariant guarded kernel and a Dirac hold. No choice of eigenbasis is
required and there is no conditioning on numerical certification. -/
theorem coupled_capped_position_law {d k : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n : Nat) (c : ℝ) (hc : 0 < c * gaussianPhaseConstant d) (q : Vec d) :
    ((retryStreamLaw d k).prod openUniform).map (coupledCappedPosition e alpha eps b n q) =
      lazyKernel (coupledGuardedKernel e alpha eps ha b n c) (retrySuccess k ^ d) q := by
  classical
  let := open_uniform_probability
  let : IsProbabilityMeasure (retryStreamLaw d k) := by unfold retryStreamLaw; infer_instance
  let := coupled_momentum_kernel_markov e alpha ha
  let μ := (retryStreamLaw d k).prod openUniform
  let A : Set (RetryStream d k × ℝ) := Prod.fst ⁻¹' allGaussianSuccess d k
  let H : Phase (Vec d) → ℝ := fun z => coupledDenseEnergy e alpha z.1 z.2
  let f := coupledCappedPosition (k := k) e alpha eps b n q
  let g := guardedUniformPosition b n H q
  let T : RetryStream d k × ℝ → Vec d × ℝ := Prod.map (coupledPairMomentum e alpha q) id
  have hA : MeasurableSet A := (all_gaussian_success_measurable d k).preimage measurable_fst
  have hf := coupled_capped_position_measurable (k := k) e alpha eps ha b n q
  have hg := guarded_uniform_position_measurable b n H (coupled_energy_measurable e alpha ha) q
  have hm := coupled_pair_momentum_measurable (k := k) e alpha q
  have hT : Measurable T := (hm.comp measurable_fst).prodMk measurable_snd
  have he1 : f =ᵐ[μ.restrict A] g ∘ T := by
    filter_upwards [ae_restrict_mem (μ := μ) hA] with r hr
    exact ite_eq_left hr
  have he2 : f =ᵐ[μ.restrict Aᶜ] fun _ => q := by
    filter_upwards [ae_restrict_mem (μ := μ) hA.compl] with r hr
    exact ite_eq_right hr
  have hs : μ.restrict A = (successVectorSource d k).prod openUniform := by
    unfold μ A
    have he : Prod.fst ⁻¹' allGaussianSuccess d k = allGaussianSuccess d k ×ˢ (univ : Set ℝ) := by ext z; simp
    rw [he,← Measure.restrict_prod_eq_prod_univ]
    rfl
  have hAmass : μ A = retrySuccess k ^ d := by
    unfold μ A
    have he : Prod.fst ⁻¹' allGaussianSuccess d k = allGaussianSuccess d k ×ˢ (univ : Set ℝ) := by ext z; simp
    rw [he,Measure.prod_prod,measure_univ,mul_one,all_gaussian_success_mass]
  change μ.map f = _
  have hsplit : μ.map f = (μ.restrict A).map f + (μ.restrict Aᶜ).map f := by
    rw [← Measure.map_add _ _ hf,Measure.restrict_add_restrict_compl hA]
  rw [hsplit,Measure.map_congr he1,Measure.map_congr he2,← Measure.map_map hg hT,hs]
  have hmap : ((successVectorSource d k).prod openUniform).map T =
      ((retrySuccess k ^ d) • coupledMomentumKernel e alpha q).prod openUniform := by
    unfold T
    rw [← Measure.map_prod_map _ _ hm measurable_id]
    have hp : (successVectorSource d k).map (coupledPairMomentum e alpha q) =
        (retrySuccess k ^ d) • coupledMomentumKernel e alpha q := by
      rw [coupled_momentum_kernel_apply e alpha ha q]
      exact coupled_momentum_success_law e alpha q k
    rw [hp,Measure.map_id]
  rw [hmap,Measure.prod_smul_left,Measure.map_smul _ hg.aemeasurable,
    guarded_uniform_position_law b n H (coupled_energy_measurable e alpha ha) _ hc (coupledMomentumKernel e alpha),
    Measure.map_const,Measure.restrict_apply_univ,measure_compl hA (measure_ne_top μ _),measure_univ,hAmass]
  rfl

end AxiomInfer.RMHMC

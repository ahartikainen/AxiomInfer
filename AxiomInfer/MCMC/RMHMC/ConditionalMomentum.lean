import AxiomInfer.MCMC.RMHMC.DiagonalMetric
import AxiomInfer.MCMC.RMHMC.SoftAbsSmooth
import AxiomInfer.MCMC.RMHMC.Volume
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AxiomInfer.RMHMC

open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

/-- Unlike static HMC, the momentum kernel depends on the position.
The invariant joint law is the composition-product, not an independent product. -/
noncomputable def conditionalPositionKernel {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (eta : Kernel S P) (K : Kernel (S × P) (S × P)) : Kernel S S :=
  (Kernel.deterministic Prod.fst measurable_fst).comp (K.comp (Kernel.id ×ₖ eta))

theorem conditional_position_markov {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (eta : Kernel S P) [IsMarkovKernel eta] (K : Kernel (S × P) (S × P)) [IsMarkovKernel K] :
    IsMarkovKernel (conditionalPositionKernel eta K) := by
  unfold conditionalPositionKernel
  infer_instance

theorem conditional_position_invariant {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (pi : Measure S) [SFinite pi] (eta : Kernel S P) [IsMarkovKernel eta]
    (K : Kernel (S × P) (S × P)) (h : K.Invariant (pi ⊗ₘ eta)) :
    (conditionalPositionKernel eta K).Invariant pi := by
  change ((Kernel.deterministic Prod.fst measurable_fst).comp (K.comp (Kernel.id ×ₖ eta))) ∘ₘ pi = pi
  rw [← Measure.comp_assoc, ← Measure.comp_assoc]
  change (Kernel.deterministic Prod.fst measurable_fst) ∘ₘ (K ∘ₘ pi.bind (Kernel.id ×ₖ eta)) = pi
  rw [← Measure.compProd_eq_comp_prod, h.def, Measure.deterministic_comp_eq_map]
  exact Measure.fst_compProd pi eta

/-- The diagonal momentum normalizing constant includes the log determinant,
not just the quadratic term. -/
noncomputable def gaussianPhaseConstant (d : Nat) : ℝ :=
  ∏ _i : Fin d, (Real.sqrt (2*Real.pi))⁻¹

theorem exp_neg_half_log (v : ℝ) (hv : 0 < v) :
    Real.exp (-(Real.log v/2)) = (Real.sqrt v)⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv, Real.exp_neg]
  congr 2
  ring

theorem diagonal_normalizer_logdet {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d) :
    diagonalNormalizer (diagonalSoftAbsMass alpha ha lambda) =
      gaussianPhaseConstant d * Real.exp (-((∑ i,Real.log (softAbs alpha (lambda i)))/2)) := by
  unfold diagonalNormalizer gaussianPhaseConstant
  rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [diagonal_softabs_variance, exp_neg_half_log _ (softAbs_positive ha _)]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), mul_inv]

noncomputable def diagonalConditionalDensity {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (lambda : Vec d → Vec d) (q p : Vec d) : ℝ≥0∞ :=
  boltzmannWeight (fun r => dot r ((diagonalSoftAbsOps alpha ha lambda).solve q r)/2)
    (diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda q))) p

theorem diagonal_conditional_density_measurable {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (lambda : Vec d → Vec d) (hl : Measurable lambda) :
    Measurable (Function.uncurry (diagonalConditionalDensity alpha ha lambda)) := by
  have hm (i : Fin d) : Measurable (fun z : Phase (Vec d) => softAbs alpha (lambda z.1 i)) :=
    ((softAbs_differentiable alpha ha).continuous.measurable).comp ((measurable_pi_apply i).comp (hl.comp measurable_fst))
  have hn : Measurable (fun z : Phase (Vec d) => diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda z.1))) := by
    unfold diagonalNormalizer
    simp only [diagonal_softabs_variance]
    exact Finset.measurable_prod _ fun i _ => (measurable_const.mul (hm i)).sqrt.inv
  have hk : Measurable (fun z : Phase (Vec d) => dot z.2 ((diagonalSoftAbsOps alpha ha lambda).solve z.1 z.2)/2) := by
    unfold dot
    simp only [diagonal_softabs_solve]
    exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
      (((measurable_pi_apply i).comp measurable_snd).div (hm i))).div_const 2
  exact (hn.mul hk.neg.exp).ennreal_ofReal

noncomputable def diagonalMomentumKernel {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) :
    Kernel (Vec d) (Vec d) :=
  (Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (diagonalConditionalDensity alpha ha lambda)

theorem diagonal_momentum_kernel_apply {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d)
    (hl : Measurable lambda) (q : Vec d) : diagonalMomentumKernel alpha ha lambda q =
      momentumLaw ((diagonalSoftAbsOps alpha ha lambda).solve q)
        (diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda q))) := by
  rw [diagonalMomentumKernel, Kernel.withDensity_apply _ (diagonal_conditional_density_measurable alpha ha lambda hl), Kernel.const_apply]
  rfl

theorem diagonal_momentum_kernel_markov {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d)
    (hl : Measurable lambda) : IsMarkovKernel (diagonalMomentumKernel alpha ha lambda) := by
  constructor
  intro q
  rw [diagonal_momentum_kernel_apply alpha ha lambda hl q]
  exact diagonal_softabs_momentum_probability alpha ha lambda q

theorem diagonal_joint_density_factor {d : Nat} (model : Model d) (alpha : ℝ) (ha : 0 < alpha)
    (lambda : Vec d → Vec d) (c : ℝ) (hc : 0 ≤ c) (z : Phase (Vec d)) :
    boltzmannWeight (fun q => -model.logDensity q) c z.1 * diagonalConditionalDensity alpha ha lambda z.1 z.2 =
      boltzmannWeight (energy model (diagonalSoftAbsOps alpha ha lambda)) (c * gaussianPhaseConstant d) z := by
  unfold diagonalConditionalDensity boltzmannWeight
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le), diagonal_normalizer_logdet alpha ha]
  unfold energy diagonalSoftAbsOps
  congr 1
  rw [show -(-model.logDensity z.1 + (∑ i, Real.log (softAbs alpha (lambda z.1 i)))/2 +
      dot z.2 (diagonalVelocity (diagonalSoftAbsMass alpha ha (lambda z.1)) z.2)/2) =
      -(-model.logDensity z.1) + -(∑ i,Real.log (softAbs alpha (lambda z.1 i)))/2 +
      -(dot z.2 (diagonalVelocity (diagonalSoftAbsMass alpha ha (lambda z.1)) z.2)/2) by ring]
  rw [Real.exp_add, Real.exp_add]
  ring

theorem diagonal_joint_law {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c) :
    (targetLaw model c) ⊗ₘ (diagonalMomentumKernel alpha ha lambda) =
      ((volume : Measure (Vec d)).prod volume).withDensity
        (boltzmannWeight (energy model (diagonalSoftAbsOps alpha ha lambda)) (c*gaussianPhaseConstant d)) := by
  letI := diagonal_momentum_kernel_markov alpha ha lambda hl
  haveI : IsSFiniteKernel ((Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (diagonalConditionalDensity alpha ha lambda)) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun q p => boltzmann_finite _ _ _)
  unfold targetLaw diagonalMomentumKernel
  have hmeas : Measurable (boltzmannWeight (fun q => -model.logDensity q) c) := boltzmann_measurable _ hm.neg c
  rw [Measure.withDensity_compProd_withDensity hmeas
    (diagonal_conditional_density_measurable alpha ha lambda hl), Measure.compProd_const]
  congr 1
  funext z
  exact diagonal_joint_density_factor model alpha ha lambda c hc z

/-- Actual position kernel for a diagonal SoftAbs model, now with normalized
position-dependent Gaussian refresh and exact joint density identity. The
implicit step derivative/unique-root hypotheses remain explicit. -/
theorem diagonal_riemannian_position_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)] (o : ImplicitOps d) (eps : ℝ)
    (he : Measurable (energy model (diagonalSoftAbsOps alpha ha lambda)))
    (D : Phase (Vec d) → Phase (Vec d) →L[ℝ] Phase (Vec d))
    (hd : ∀ z, HasFDerivAt (generalizedStep o eps) (D z) z) (hs : ∀ z, PreservesOmega (D z))
    (even : ∀ q p, o.force q (-p) = o.force q p) (odd : ∀ q p, o.velocity q (-p) = -o.velocity q p) :
    let hp := (flip_preserves (volume : Measure (Vec d))).comp (generalized_preserves_volume o eps D hd hs)
    (conditionalPositionKernel (diagonalMomentumKernel alpha ha lambda)
      (riemannianPhaseKernel model (diagonalSoftAbsOps alpha ha lambda) o eps (c*gaussianPhaseConstant d) he hp.measurable)).Invariant
      (targetLaw model c) := by
  letI := diagonal_momentum_kernel_markov alpha ha lambda hl
  apply conditional_position_invariant
  rw [diagonal_joint_law model hm alpha ha lambda hl c hc]
  exact riemannian_phase_invariant model _ o eps _ he D hd hs even odd

end AxiomInfer.RMHMC

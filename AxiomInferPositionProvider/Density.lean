import AxiomInferPositionProvider.Momentum
import AxiomInfer.MCMC.RMHMC.CoupledDensity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

noncomputable def providerGaussianLaw {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) : Measure (Vec d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (providerMomentumFactor s q).mulVec

theorem provider_momentum_linear_measurable {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    Measurable (providerMomentumFactor s q).mulVec := by
  let f : Vec d →ₗ[ℝ] Vec d := Matrix.toLin' (providerMomentumFactor s q)
  exact f.continuous_of_finiteDimensional.measurable

theorem provider_gaussian_probability {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    IsProbabilityMeasure (providerGaussianLaw s q) := by
  unfold providerGaussianLaw
  constructor
  rw [Measure.map_apply (provider_momentum_linear_measurable s q) MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- The basis is chosen only at a fixed position in the proof. The actual
factor is basis independent, including at repeated eigenvalues. -/
theorem provider_gaussian_spectral_factor {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) (B : OrthogonalBasis d) (vals : Vec d)
    (hs : negativeHessian s.bound q = spectralCompose B.U vals) :
    providerGaussianLaw s q =
      ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
        (scaleGaussian (diagonalSoftAbsMass (s.alpha : ℝ) (by exact_mod_cast s.positive) vals).variance)).map B.U.mulVec := by
  let hA := s.hessianSymmetric q
  let BT : OrthogonalBasis d := ⟨B.U.transpose,by simpa using B.right,by simpa using B.left⟩
  let m := diagonalSoftAbsMass (s.alpha : ℝ) (by exact_mod_cast s.positive) vals
  have hscale : Measurable (scaleGaussian m.variance) :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  have hB := (orthogonal_volume B).measurable
  have hBT := (orthogonal_volume BT).measurable
  have hfactor : (providerMomentumFactor s q).mulVec =
      B.U.mulVec ∘ scaleGaussian m.variance ∘ BT.U.mulVec := by
    funext x
    unfold providerMomentumFactor
    rw [spectral_function_witness _ hA B vals hs]
    simp only [spectralCompose,Function.comp_apply,← Matrix.mulVec_mulVec]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [scaleGaussian,m,diagonal_softabs_variance,softAbsRoot,BT,Function.comp_apply]
  unfold providerGaussianLaw
  rw [hfactor,← Measure.map_map hB (hscale.comp hBT),← Measure.map_map hscale hBT,standard_gaussian_orthogonal BT]

/-- Normalized conditional momentum density uses the exact same metric,
log determinant and velocity as the Hamiltonian. -/
noncomputable def providerConditionalDensity {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q p : Vec d) : ℝ≥0∞ :=
  boltzmannWeight (fun r => dot r (s.velocity q r)/2)
    (gaussianPhaseConstant d * Real.exp (-(Real.log (s.metric q).det/2))) p

theorem provider_gaussian_density {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    providerGaussianLaw s q = (volume : Measure (Vec d)).withDensity (providerConditionalDensity s q) := by
  let hA := s.hessianSymmetric q
  let B := hermitianBasis hA
  let vals := hA.eigenvalues
  have ha : 0 < (s.alpha : ℝ) := by exact_mod_cast s.positive
  have hs : negativeHessian s.bound q = spectralCompose B.U vals := hermitian_spectral_witness hA
  have hG : s.metric q = spectralCompose B.U (softAbs (s.alpha : ℝ) ∘ vals) :=
    spectral_function_witness _ hA B vals hs
  have hI : (s.metric q)⁻¹ = spectralCompose B.U (fun i => (softAbs (s.alpha : ℝ) (vals i))⁻¹) := by
    rw [hG]
    exact Matrix.inv_eq_right_inv (spectral_inverse_product B (softAbs (s.alpha : ℝ) ∘ vals) (fun i => (softAbs_positive ha (vals i)).ne'))
  have hv : s.velocity q = spectralSolve B.U (softAbs (s.alpha : ℝ) ∘ vals) := by
    funext p
    change (s.metric q)⁻¹.mulVec p = _
    rw [hI,spectral_solve_matrix]
    rfl
  have hn : diagonalNormalizer (diagonalSoftAbsMass (s.alpha : ℝ) ha vals) =
      gaussianPhaseConstant d * Real.exp (-(Real.log (s.metric q).det/2)) := by
    rw [diagonal_normalizer_logdet (s.alpha : ℝ) ha,hG,spectral_det]
    simp only [Function.comp_apply]
    rw [Real.log_prod (fun j _ => (softAbs_positive ha (vals j)).ne')]
  rw [provider_gaussian_spectral_factor s q B vals hs,dense_gaussian_density]
  unfold momentumLaw providerConditionalDensity
  simp only [diagonal_softabs_variance]
  rw [hn,hv]
  rfl

/-- Measurability follows from the model metric differentiability already
required by the drift Jacobian. No global measurable basis is assumed. -/
theorem provider_density_velocity_measurable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) :
    Measurable (fun z : Phase (Vec d) => s.velocity z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun z : Phase (Vec d) => ∑ j, (s.metric z.1)⁻¹ i j * z.2 j)
  apply Finset.measurable_sum _
  intro j _
  have hd : Differentiable ℝ (fun x => (s.metric x)⁻¹ i j) := fun x =>
    model_matrix_inverse_entry_differentiable s.metric x (hm x) (provider_metric_det_positive s x).ne' i j
  exact (hd.continuous.measurable.comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)

theorem provider_logdet_measurable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) :
    Measurable (fun q => Real.log (s.metric q).det) := by
  apply Real.measurable_log.comp
  have hd : Differentiable ℝ (fun x => (s.metric x).det) := fun x =>
    model_matrix_det_differentiable s.metric x (hm x)
  exact hd.continuous.measurable

theorem provider_kinetic_measurable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) :
    Measurable (fun z : Phase (Vec d) => dot z.2 (s.velocity z.1 z.2)/2) := by
  unfold dot
  exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
    ((measurable_pi_apply i).comp (provider_density_velocity_measurable s hm))).div_const 2

theorem provider_conditional_density_measurable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) :
    Measurable (Function.uncurry (providerConditionalDensity s)) := by
  exact ((measurable_const.mul (((provider_logdet_measurable s hm).comp measurable_fst).div_const 2).neg.exp).mul
    (provider_kinetic_measurable s hm).neg.exp).ennreal_ofReal

noncomputable def providerMomentumKernel {d : Nat} {model : Model d} (s : SoftAbsProvider model) : Kernel (Vec d) (Vec d) :=
  (Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (providerConditionalDensity s)

theorem provider_momentum_kernel_apply {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) (q : Vec d) :
    providerMomentumKernel s q = providerGaussianLaw s q := by
  rw [providerMomentumKernel,Kernel.withDensity_apply _ (provider_conditional_density_measurable s hm),Kernel.const_apply,
    provider_gaussian_density s q]

theorem provider_momentum_kernel_markov {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) : IsMarkovKernel (providerMomentumKernel s) := by
  constructor
  intro q
  rw [provider_momentum_kernel_apply s hm q]
  exact provider_gaussian_probability s q

theorem provider_energy_measurable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) : Measurable (RMHMC.energy model s.metricOps) := by
  have hD : Differentiable ℝ model.logDensity := fun q => (s.bound.oracle.correct q).1
  have hU : Measurable model.logDensity := hD.continuous.measurable
  exact ((hU.comp measurable_fst).neg.add (((provider_logdet_measurable s hm).comp measurable_fst).div_const 2)).add
    (provider_kinetic_measurable s hm)

theorem provider_joint_density_factor {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : ℝ) (hc : 0 ≤ c) (z : Phase (Vec d)) :
    boltzmannWeight (fun q => -model.logDensity q) c z.1 * providerConditionalDensity s z.1 z.2 =
      boltzmannWeight (RMHMC.energy model s.metricOps) (c*gaussianPhaseConstant d) z := by
  unfold providerConditionalDensity boltzmannWeight
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le)]
  congr 1
  change _ = _ * Real.exp (-(-model.logDensity z.1 + Real.log (s.metric z.1).det / 2 + dot z.2 (s.velocity z.1 z.2)/2))
  rw [show -(-model.logDensity z.1 + Real.log (s.metric z.1).det / 2 + dot z.2 (s.velocity z.1 z.2)/2) =
    -(-model.logDensity z.1) + -(Real.log (s.metric z.1).det/2) + -(dot z.2 (s.velocity z.1 z.2)/2) by ring]
  rw [Real.exp_add,Real.exp_add]
  ring

theorem provider_joint_law {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) (c : ℝ) (hc : 0 ≤ c) :
    (targetLaw model c) ⊗ₘ (providerMomentumKernel s) =
      ((volume : Measure (Vec d)).prod volume).withDensity
        (boltzmannWeight (RMHMC.energy model s.metricOps) (c*gaussianPhaseConstant d)) := by
  haveI : IsSFiniteKernel ((Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (providerConditionalDensity s)) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun q p => boltzmann_finite _ _ _)
  have hD : Differentiable ℝ model.logDensity := fun q => (s.bound.oracle.correct q).1
  have hU : Measurable (fun q => -model.logDensity q) := hD.continuous.measurable.neg
  unfold targetLaw providerMomentumKernel
  rw [Measure.withDensity_compProd_withDensity (boltzmann_measurable _ hU c)
    (provider_conditional_density_measurable s hm),Measure.compProd_const]
  congr 1
  funext z
  exact provider_joint_density_factor s c hc z

end AxiomInfer.Provider

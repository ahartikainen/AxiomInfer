import AxiomInfer.MCMC.RMHMC.CoupledMomentumLaw
import AxiomInfer.MCMC.RMHMC.CoupledImplicitJacobian
import AxiomInfer.MCMC.RMHMC.DenseConditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-- Standard Gaussian is invariant under every exact orthogonal basis,
including its transpose. No choice of basis as a function of position
needs to be measurable. -/
theorem standard_gaussian_orthogonal {d : Nat} (B : OrthogonalBasis d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map B.U.mulVec =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  let m : DiagonalMass d := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  have he : diagonalVelocity m = id := by funext x i; simp [diagonalVelocity,m]
  have hs : spectralSolve B.U (fun i => (m.variance i : ℝ)) = id := by
    funext x
    simp only [spectralSolve,m,NNReal.coe_one,div_one]
    rw [Matrix.mulVec_mulVec,B.right,Matrix.one_mulVec]
    rfl
  have h := dense_momentum_density B m
  rw [hs,← he,diagonal_momentum_product] at h
  exact h

/-- The basis-independent symmetric factor has the same pushforward as
an orthogonal spectral factor with independent scaled normals. -/
theorem coupled_gaussian_spectral_factor {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha)
    (q : Vec d) (B : OrthogonalBasis d) (s : Vec d)
    (hs : coupledMatrix e q = spectralCompose B.U s) :
    coupledGaussianLaw e alpha q =
      ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
        (scaleGaussian (diagonalSoftAbsMass alpha ha s).variance)).map B.U.mulVec := by
  let hA : (coupledMatrix e q).IsHermitian := coupled_hessian_hermitian e q
  let BT : OrthogonalBasis d := ⟨B.U.transpose,by simpa using B.right,by simpa using B.left⟩
  let m := diagonalSoftAbsMass alpha ha s
  have hscale : Measurable (scaleGaussian m.variance) :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  have hB := (orthogonal_volume B).measurable
  have hBT := (orthogonal_volume BT).measurable
  have hfactor : (coupledMomentumFactor e alpha q).mulVec =
      B.U.mulVec ∘ scaleGaussian m.variance ∘ BT.U.mulVec := by
    funext x
    unfold coupledMomentumFactor
    rw [spectral_function_witness _ hA B s hs]
    simp only [spectralCompose,Function.comp_apply,← Matrix.mulVec_mulVec]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
    simp only [scaleGaussian,m,diagonal_softabs_variance,softAbsRoot,BT,Function.comp_apply]
  unfold coupledGaussianLaw
  rw [hfactor,← Measure.map_map hB (hscale.comp hBT),← Measure.map_map hscale hBT,standard_gaussian_orthogonal BT]

/-- Position-dependent density, expressed without a measurable selection
of eigenvectors. -/
noncomputable def coupledConditionalDensity {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q p : Vec d) : ℝ≥0∞ :=
  boltzmannWeight (fun r => dot r (coupledDenseVelocity e alpha q r)/2)
    (gaussianPhaseConstant d * Real.exp (-(Real.log (coupledMetric e alpha q).det/2))) p

theorem coupled_gaussian_density {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) (q : Vec d) :
    coupledGaussianLaw e alpha q = (volume : Measure (Vec d)).withDensity (coupledConditionalDensity e alpha q) := by
  let hA : (coupledMatrix e q).IsHermitian := coupled_hessian_hermitian e q
  let B := hermitianBasis hA
  let s := hA.eigenvalues
  have hs : coupledMatrix e q = spectralCompose B.U s := hermitian_spectral_witness hA
  have hG : coupledMetric e alpha q = spectralCompose B.U (softAbs alpha ∘ s) :=
    spectral_function_witness _ hA B s hs
  have hI : (coupledMetric e alpha q)⁻¹ = spectralCompose B.U (fun i => (softAbs alpha (s i))⁻¹) := by
    rw [hG]
    exact Matrix.inv_eq_right_inv (spectral_inverse_product B (softAbs alpha ∘ s) (fun i => (softAbs_positive ha (s i)).ne'))
  have hv : coupledDenseVelocity e alpha q = spectralSolve B.U (softAbs alpha ∘ s) := by
    funext p
    unfold coupledDenseVelocity
    rw [hI,spectral_solve_matrix]
    rfl
  have hn : diagonalNormalizer (diagonalSoftAbsMass alpha ha s) =
      gaussianPhaseConstant d * Real.exp (-(Real.log (coupledMetric e alpha q).det/2)) := by
    rw [diagonal_normalizer_logdet alpha ha,hG,spectral_det]
    simp only [Function.comp_apply]
    rw [Real.log_prod (fun j _ => (softAbs_positive ha (s j)).ne')]
  rw [coupled_gaussian_spectral_factor e alpha ha q B s hs,dense_gaussian_density]
  unfold momentumLaw coupledConditionalDensity
  simp only [diagonal_softabs_variance]
  rw [hn,hv]
  rfl

/-- The model's metric and determinant are continuous on all positions
for positive alpha, including repeated eigenvalues. -/
theorem coupled_density_velocity_measurable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) :
    Measurable (fun z : Phase (Vec d) => coupledDenseVelocity e alpha z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  unfold coupledDenseVelocity Matrix.mulVec dotProduct
  apply Finset.measurable_sum _
  intro j _
  have hd : Differentiable ℝ (fun x => (coupledMetric e alpha x)⁻¹ i j) := fun x =>
    model_matrix_inverse_entry_differentiable (coupledMetric e alpha) x
      (coupled_metric_differentiableAt e alpha ha x) (coupled_metric_det_pos e alpha ha x).ne' i j
  exact (hd.continuous.measurable.comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)

theorem coupled_logdet_measurable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) :
    Measurable (fun q => Real.log (coupledMetric e alpha q).det) := by
  apply Real.measurable_log.comp
  have hd : Differentiable ℝ (fun x => (coupledMetric e alpha x).det) := fun x =>
    model_matrix_det_differentiable (coupledMetric e alpha) x (coupled_metric_differentiableAt e alpha ha x)
  exact hd.continuous.measurable

theorem coupled_kinetic_measurable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) :
    Measurable (fun z : Phase (Vec d) => dot z.2 (coupledDenseVelocity e alpha z.1 z.2)/2) := by
  unfold dot
  exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
    ((measurable_pi_apply i).comp (coupled_density_velocity_measurable e alpha ha))).div_const 2

theorem coupled_conditional_density_measurable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) :
    Measurable (Function.uncurry (coupledConditionalDensity e alpha)) := by
  exact ((measurable_const.mul (((coupled_logdet_measurable e alpha ha).comp measurable_fst).div_const 2).neg.exp).mul
    (coupled_kinetic_measurable e alpha ha).neg.exp).ennreal_ofReal

noncomputable def coupledMomentumKernel {d : Nat} (e : MultiPoly d) (alpha : ℝ) : Kernel (Vec d) (Vec d) :=
  (Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (coupledConditionalDensity e alpha)

theorem coupled_momentum_kernel_apply {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) (q : Vec d) :
    coupledMomentumKernel e alpha q = coupledGaussianLaw e alpha q := by
  rw [coupledMomentumKernel,Kernel.withDensity_apply _ (coupled_conditional_density_measurable e alpha ha),Kernel.const_apply,
    coupled_gaussian_density e alpha ha]

theorem coupled_momentum_kernel_markov {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) :
    IsMarkovKernel (coupledMomentumKernel e alpha) := by
  constructor
  intro q
  rw [coupled_momentum_kernel_apply e alpha ha q]
  exact coupled_gaussian_probability e alpha q

theorem coupled_energy_measurable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) :
    Measurable (fun z : Phase (Vec d) => coupledDenseEnergy e alpha z.1 z.2) := by
  have hD : Differentiable ℝ e.eval := fun x => (multi_poly_derivative e x).differentiableAt
  have hU : Measurable e.eval := hD.continuous.measurable
  exact ((hU.comp measurable_fst).add (((coupled_logdet_measurable e alpha ha).comp measurable_fst).div_const 2)).add
    (coupled_kinetic_measurable e alpha ha)

theorem coupled_joint_density_factor {d : Nat} (e : MultiPoly d) (alpha : ℝ) (c : ℝ) (hc : 0 ≤ c) (z : Phase (Vec d)) :
    boltzmannWeight (fun q => -(coupledModel e).logDensity q) c z.1 * coupledConditionalDensity e alpha z.1 z.2 =
      boltzmannWeight (fun a : Phase (Vec d) => coupledDenseEnergy e alpha a.1 a.2) (c*gaussianPhaseConstant d) z := by
  unfold coupledConditionalDensity boltzmannWeight coupledDenseEnergy coupledModel
  simp only [neg_neg]
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le)]
  congr 1
  rw [show -(e.eval z.1 + Real.log (coupledMetric e alpha z.1).det / 2 + dot z.2 (coupledDenseVelocity e alpha z.1 z.2) / 2) =
    -e.eval z.1 + -(Real.log (coupledMetric e alpha z.1).det / 2) + -(dot z.2 (coupledDenseVelocity e alpha z.1 z.2) / 2) by ring]
  rw [Real.exp_add,Real.exp_add]
  ring

theorem coupled_joint_law {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) (c : ℝ) (hc : 0 ≤ c) :
    (targetLaw (coupledModel e) c) ⊗ₘ (coupledMomentumKernel e alpha) =
      ((volume : Measure (Vec d)).prod volume).withDensity
        (boltzmannWeight (fun z : Phase (Vec d) => coupledDenseEnergy e alpha z.1 z.2) (c*gaussianPhaseConstant d)) := by
  haveI : IsSFiniteKernel ((Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (coupledConditionalDensity e alpha)) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun q p => boltzmann_finite _ _ _)
  have hD : Differentiable ℝ e.eval := fun x => (multi_poly_derivative e x).differentiableAt
  have hU : Measurable e.eval := hD.continuous.measurable
  have hm : Measurable (fun q => -(coupledModel e).logDensity q) := by simpa [coupledModel] using hU
  unfold targetLaw coupledMomentumKernel
  rw [Measure.withDensity_compProd_withDensity (boltzmann_measurable _ hm c)
    (coupled_conditional_density_measurable e alpha ha),Measure.compProd_const]
  congr 1
  funext z
  exact coupled_joint_density_factor e alpha c hc z

end AxiomInfer.RMHMC

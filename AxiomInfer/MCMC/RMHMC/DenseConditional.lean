import AxiomInfer.MCMC.RMHMC.DenseMomentum
import AxiomInfer.MCMC.RMHMC.ConditionalMomentum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

theorem orthogonal_det_abs {d : Nat} (B : OrthogonalBasis d) : |B.U.det| = 1 := by
  have h := congrArg Matrix.det B.left
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  have hs : |B.U.det|^2 = 1 := by rw [sq_abs,pow_two,h]
  nlinarith only [hs,abs_nonneg B.U.det,sq_nonneg (|B.U.det|-1)]

theorem orthogonal_volume {d : Nat} (B : OrthogonalBasis d) :
    MeasurePreserving B.U.mulVec (volume : Measure (Vec d)) volume := by
  let f : Vec d →ₗ[ℝ] Vec d := Matrix.toLin' B.U
  have hd : LinearMap.det f = B.U.det := LinearMap.det_toLin' _
  have hn : LinearMap.det f ≠ 0 := by
    rw [hd]; exact abs_pos.mp (by rw [orthogonal_det_abs B]; norm_num)
  have hm := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hn (volume : Measure (Vec d))
  have h := orthogonal_det_abs B
  rw [hd,abs_inv,h,inv_one,ENNReal.ofReal_one,one_smul] at hm
  exact ⟨f.continuous_of_finiteDimensional.measurable,hm⟩

theorem orthogonal_dot {d : Nat} (B : OrthogonalBasis d) (x y : Vec d) :
    dot (B.U.mulVec x) (B.U.mulVec y) = dot x y := by
  change dotProduct (B.U.mulVec x) (B.U.mulVec y) = dotProduct x y
  rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,B.left,Matrix.one_mulVec]
  exact dotProduct_comm _ _

theorem spectral_solve_rotated {d : Nat} (B : OrthogonalBasis d) (s x : Vec d) :
    spectralSolve B.U s (B.U.mulVec x) = B.U.mulVec (fun i => x i/s i) := by
  unfold spectralSolve
  rw [Matrix.mulVec_mulVec,B.left,Matrix.one_mulVec]

theorem dense_kinetic_rotated {d : Nat} (B : OrthogonalBasis d) (m : DiagonalMass d) (x : Vec d) :
    dot (B.U.mulVec x) (spectralSolve B.U (fun i => (m.variance i : ℝ)) (B.U.mulVec x))/2 =
      dot x (diagonalVelocity m x)/2 := by
  rw [spectral_solve_rotated,orthogonal_dot]
  rfl

theorem dense_momentum_density {d : Nat} (B : OrthogonalBasis d) (m : DiagonalMass d) :
    (momentumLaw (diagonalVelocity m) (diagonalNormalizer m)).map B.U.mulVec =
      momentumLaw (spectralSolve B.U (fun i => (m.variance i : ℝ))) (diagonalNormalizer m) := by
  let v := fun i : Fin d => (m.variance i : ℝ)
  have hvol := orthogonal_volume B
  have hv : Measurable (spectralSolve B.U v) := by
    rw [show spectralSolve B.U v = (spectralCompose B.U (fun i => (v i)⁻¹)).mulVec from funext (spectral_solve_matrix B.U v)]
    let f : Vec d →ₗ[ℝ] Vec d := Matrix.toLin' (spectralCompose B.U (fun i => (v i)⁻¹))
    exact f.continuous_of_finiteDimensional.measurable
  let dens := boltzmannWeight (fun p => dot p (spectralSolve B.U v p)/2) (diagonalNormalizer m)
  have hmeas : Measurable dens := boltzmann_measurable _ (kinetic_measurable _ hv) _
  ext s hs
  rw [Measure.map_apply hvol.measurable hs]
  unfold momentumLaw
  rw [withDensity_apply _ (hvol.measurable hs),withDensity_apply _ hs]
  change (∫⁻ x in B.U.mulVec ⁻¹' s,boltzmannWeight (fun p => dot p (diagonalVelocity m p)/2) (diagonalNormalizer m) x) = ∫⁻ x in s,dens x
  rw [← hvol.setLIntegral_comp_preimage hs hmeas]
  apply lintegral_congr
  intro x
  have he := dense_kinetic_rotated B m x
  dsimp [v] at *
  simp only [dens,boltzmannWeight,v]
  rw [he]

theorem dense_gaussian_density {d : Nat} (B : OrthogonalBasis d) (m : DiagonalMass d) :
    ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (AxiomInfer.Probability.scaleGaussian m.variance)).map B.U.mulVec =
      momentumLaw (spectralSolve B.U (fun i => (m.variance i : ℝ))) (diagonalNormalizer m) := by
  rw [dense_momentum_pushforward m B.U,dense_momentum_density B m]

noncomputable def denseSoftAbsOps {d : Nat} (alpha : ℝ) (basis : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) : MetricOps d where
  solve q := spectralSolve (basis q).U (softAbs alpha ∘ lambda q)
  logDet q := ∑ i,Real.log (softAbs alpha (lambda q i))

theorem dense_ops_logdet {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) (q : Vec d) :
    (denseSoftAbsOps alpha B lambda).logDet q = Real.log (spectralCompose (B q).U (softAbs alpha ∘ lambda q)).det := by
  rw [spectral_det]
  change (∑ i,Real.log (softAbs alpha (lambda q i))) = Real.log (∏ i,softAbs alpha (lambda q i))
  rw [Real.log_prod (fun j _ => (softAbs_positive ha (lambda q j)).ne')]

noncomputable def denseConditionalDensity {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (basis : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) (q p : Vec d) : ℝ≥0∞ :=
  boltzmannWeight (fun r => dot r ((denseSoftAbsOps alpha basis lambda).solve q r)/2)
    (diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda q))) p

theorem dense_conditional_density_measurable {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) :
    Measurable (Function.uncurry (denseConditionalDensity alpha ha B lambda)) := by
  have hm (i : Fin d) : Measurable (fun z : Phase (Vec d) => softAbs alpha (lambda z.1 i)) :=
    ((softAbs_differentiable alpha ha).continuous.measurable).comp ((measurable_pi_apply i).comp (hl.comp measurable_fst))
  have hn : Measurable (fun z : Phase (Vec d) => diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda z.1))) := by
    unfold diagonalNormalizer
    simp only [diagonal_softabs_variance]
    exact Finset.measurable_prod _ fun i _ => (measurable_const.mul (hm i)).sqrt.inv
  have hb (i j : Fin d) : Measurable (fun z : Phase (Vec d) => (B z.1).U i j) :=
    (hB i j).comp measurable_fst
  have hp (i : Fin d) : Measurable (fun z : Phase (Vec d) => z.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hproj (i : Fin d) : Measurable (fun z : Phase (Vec d) => ((B z.1).U.transpose.mulVec z.2) i) :=
    by
      change Measurable (fun z : Phase (Vec d) => ∑ j,(B z.1).U j i*z.2 j)
      exact Finset.measurable_sum _ fun j _ => (hb j i).mul (hp j)
  have hsolve (i : Fin d) : Measurable (fun z : Phase (Vec d) => (denseSoftAbsOps alpha B lambda).solve z.1 z.2 i) :=
    by
      change Measurable (fun z : Phase (Vec d) => ∑ j,(B z.1).U i j*(((B z.1).U.transpose.mulVec z.2) j/softAbs alpha (lambda z.1 j)))
      exact Finset.measurable_sum _ fun j _ => (hb i j).mul ((hproj j).div (hm j))
  have hk : Measurable (fun z : Phase (Vec d) => dot z.2 ((denseSoftAbsOps alpha B lambda).solve z.1 z.2)/2) :=
    (Finset.measurable_sum _ fun i _ => (hp i).mul (hsolve i)).div_const 2
  exact (hn.mul hk.neg.exp).ennreal_ofReal

noncomputable def denseMomentumKernel {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) : Kernel (Vec d) (Vec d) :=
  (Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (denseConditionalDensity alpha ha B lambda)

theorem dense_momentum_kernel_apply {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (q : Vec d) :
    denseMomentumKernel alpha ha B lambda q = momentumLaw ((denseSoftAbsOps alpha B lambda).solve q) (diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda q))) := by
  rw [denseMomentumKernel,Kernel.withDensity_apply _ (dense_conditional_density_measurable alpha ha B lambda hB hl),Kernel.const_apply]
  rfl

theorem dense_momentum_kernel_markov {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) :
    IsMarkovKernel (denseMomentumKernel alpha ha B lambda) := by
  constructor
  intro q
  rw [dense_momentum_kernel_apply alpha ha B lambda hB hl q]
  change IsProbabilityMeasure (momentumLaw (spectralSolve (B q).U (fun i => (diagonalSoftAbsMass alpha ha (lambda q)).variance i)) (diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda q))))
  rw [← dense_momentum_density (B q) (diagonalSoftAbsMass alpha ha (lambda q))]
  exact (Measure.isProbabilityMeasure_map_iff (orthogonal_volume (B q)).measurable.aemeasurable).2
    (diagonal_momentum_probability (diagonalSoftAbsMass alpha ha (lambda q)))

theorem dense_joint_density_factor {d : Nat} (model : Model d) (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) (c : ℝ) (hc : 0 ≤ c) (z : Phase (Vec d)) :
    boltzmannWeight (fun q => -model.logDensity q) c z.1 * denseConditionalDensity alpha ha B lambda z.1 z.2 =
      boltzmannWeight (energy model (denseSoftAbsOps alpha B lambda)) (c*gaussianPhaseConstant d) z := by
  unfold denseConditionalDensity boltzmannWeight
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le),diagonal_normalizer_logdet alpha ha]
  unfold energy
  congr 1
  rw [show -(-model.logDensity z.1+(denseSoftAbsOps alpha B lambda).logDet z.1/2+dot z.2 ((denseSoftAbsOps alpha B lambda).solve z.1 z.2)/2) =
    -(-model.logDensity z.1) + -((∑ i,Real.log (softAbs alpha (lambda z.1 i)))/2) + -(dot z.2 ((denseSoftAbsOps alpha B lambda).solve z.1 z.2)/2) by simp [denseSoftAbsOps]; ring]
  rw [Real.exp_add,Real.exp_add]
  ring

theorem dense_joint_law {d : Nat} (model : Model d) (hm : Measurable model.logDensity) (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d) (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c) :
    (targetLaw model c) ⊗ₘ (denseMomentumKernel alpha ha B lambda) =
      ((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (energy model (denseSoftAbsOps alpha B lambda)) (c*gaussianPhaseConstant d)) := by
  haveI : IsSFiniteKernel ((Kernel.const (Vec d) (volume : Measure (Vec d))).withDensity (denseConditionalDensity alpha ha B lambda)) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun q p => boltzmann_finite _ _ _)
  unfold targetLaw denseMomentumKernel
  have hmeas : Measurable (boltzmannWeight (fun q => -model.logDensity q) c) := boltzmann_measurable _ hm.neg c
  rw [Measure.withDensity_compProd_withDensity hmeas
    (dense_conditional_density_measurable alpha ha B lambda hB hl),Measure.compProd_const]
  congr 1
  funext z
  exact dense_joint_density_factor model alpha ha B lambda c hc z

theorem dense_riemannian_position_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (alpha : ℝ) (ha : 0 < alpha) (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)] (o : ImplicitOps d) (eps : ℝ)
    (he : Measurable (energy model (denseSoftAbsOps alpha B lambda)))
    (D : Phase (Vec d) → Phase (Vec d) →L[ℝ] Phase (Vec d))
    (hd : ∀ z, HasFDerivAt (generalizedStep o eps) (D z) z) (hs : ∀ z, PreservesOmega (D z))
    (even : ∀ q p, o.force q (-p) = o.force q p) (odd : ∀ q p, o.velocity q (-p) = -o.velocity q p) :
    let hp := (flip_preserves (volume : Measure (Vec d))).comp (generalized_preserves_volume o eps D hd hs)
    (conditionalPositionKernel (denseMomentumKernel alpha ha B lambda)
      (riemannianPhaseKernel model (denseSoftAbsOps alpha B lambda) o eps (c*gaussianPhaseConstant d) he hp.measurable)).Invariant (targetLaw model c) := by
  letI := dense_momentum_kernel_markov alpha ha B lambda hB hl
  apply conditional_position_invariant
  rw [dense_joint_law model hm alpha ha B lambda hB hl c hc]
  exact riemannian_phase_invariant model _ o eps _ he D hd hs even odd

end AxiomInfer.RMHMC

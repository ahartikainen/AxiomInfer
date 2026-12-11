import AxIRMProvider.Hessian
import AxiomInfer.MCMC.RMHMC.HamiltonianCalculus

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace AxiomInfer.Provider

open AxiomInfer.HMC AxiomInfer.RMHMC
open scoped BigOperators Matrix.Norms.Elementwise

/-- Higher-order provider extension. Hessian symmetry and the genuine
coordinate derivative of its negative Hessian are explicit obligations.
No differentiability of a selected eigenbasis or native AxA is assumed. -/
structure SoftAbsProvider {d : Nat} (model : Model d) where
  bound : BoundProvider model
  alpha : ℚ
  positive : 0 < alpha
  hessianSymmetric : ∀ q, (negativeHessian bound q).IsHermitian
  third : Vec d → Fin d → DenseMat d
  thirdCorrect : ∀ q i, HasDerivAt (fun t => negativeHessian bound (coordinatePath q i t)) (third q i) 0

noncomputable def SoftAbsProvider.metric {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) : DenseMat d := denseSoftAbsMetric (s.alpha : ℝ) (negativeHessian s.bound q)

noncomputable def SoftAbsProvider.metricPartial {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) (i : Fin d) : DenseMat d :=
  let h := s.hessianSymmetric q
  spectralDifferential (hermitianBasis h) h.eigenvalues (softAbs (s.alpha : ℝ)) (s.third q i)

noncomputable def SoftAbsProvider.metricOps {d : Nat} {model : Model d} (s : SoftAbsProvider model) : MetricOps d :=
  ⟨fun q p => (s.metric q)⁻¹.mulVec p, fun q => Real.log (s.metric q).det⟩

noncomputable def SoftAbsProvider.force {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q p : Vec d) : Vec d := denseForceFormula (s.bound.oracle.eval q) (s.metric q)⁻¹ (s.metricPartial q) p

noncomputable def SoftAbsProvider.velocity {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q p : Vec d) : Vec d := s.metricOps.solve q p

theorem provider_metric_spd {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    (s.metric q).PosDef := by
  let h := s.hessianSymmetric q
  let B := hermitianBasis h
  have hu : IsUnit B.U := ⟨⟨B.U,B.U.transpose,B.right,B.left⟩,rfl⟩
  unfold SoftAbsProvider.metric denseSoftAbsMetric
  rw [spectral_function_witness _ h _ _ (hermitian_spectral_witness h)]
  change (spectralCompose B.U (softAbs (s.alpha : ℝ) ∘ h.eigenvalues)).PosDef
  simpa only [softAbsMetric, softAbsDiagonal, spectralCompose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.comp_def] using softAbs_metric_spd (by exact_mod_cast s.positive : 0 < (s.alpha : ℝ)) h.eigenvalues B.U hu

theorem provider_metric_det_positive {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    0 < (s.metric q).det :=
  softabs_metric_det_positive _ (by exact_mod_cast s.positive) _ (s.hessianSymmetric q)

theorem provider_metric_symmetric {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    (s.metric q).transpose = s.metric q := by
  simpa only [SoftAbsProvider.metric, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (softabs_metric_symmetric (s.alpha : ℝ) _ (s.hessianSymmetric q)).eq

theorem provider_metric_path_derivative {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) (i : Fin d) :
    HasDerivAt (fun t => s.metric (coordinatePath q i t)) (s.metricPartial q i) 0 := by
  have h := (softabs_symmetric_hasFDerivWithinAt (s.alpha : ℝ) (by exact_mod_cast s.positive)
    (negativeHessian s.bound q) (s.hessianSymmetric q)).comp_hasFDerivAt_of_eq 0
      (s.thirdCorrect q i).hasFDerivAt
      (Filter.Eventually.of_forall fun t => s.hessianSymmetric (coordinatePath q i t))
      (by rw [coordinate_path_zero])
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    Function.comp_def, SoftAbsProvider.metric, denseSoftAbsMetric, SoftAbsProvider.metricPartial] using h.hasDerivAt

/-- The force differentiates the actual model-bound energy, with a
single common metric used for inverse, determinant and derivatives. -/
theorem provider_energy_position_derivative {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q p : Vec d) (i : Fin d) :
    HasDerivAt (fun t => energy model s.metricOps (coordinatePath q i t,p)) (s.force q p i) 0 := by
  let G := fun t => s.metric (coordinatePath q i t)
  let D := s.metricPartial q i
  have h0 : G 0 = s.metric q := by simp [G,coordinate_path_zero]
  have hg : ∀ j k, HasDerivAt (fun t => G t j k) (D j k) 0 :=
    fun j k => hasDerivAt_pi.mp (hasDerivAt_pi.mp (provider_metric_path_derivative s q i) j) k
  have hd : 0 < (G 0).det := by rw [h0]; exact provider_metric_det_positive s q
  have hs : (G 0).transpose = G 0 := by rw [h0]; exact provider_metric_symmetric s q
  have h := dense_force_from_derivative_contract (fun t => model.logDensity (coordinatePath q i t))
    (fun t => Real.log (G t).det) (fun t => dot p ((G t)⁻¹.mulVec p)) 0 (s.bound.oracle.eval q) p
    (G 0)⁻¹ (s.metricPartial q) i (provider_logdensity_path_derivative s.bound q i)
    (matrix_logdet_path G D 0 hg hd) (kinetic_path_derivative G D 0 p hg hd.ne' hs)
  rw [h0] at h
  exact h

/-- The velocity is the genuine momentum derivative of the same energy.
The inverse metric symmetry is derived above, not assumed for an
independent velocity oracle. -/
theorem provider_energy_momentum_derivative {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q p : Vec d) (i : Fin d) :
    HasDerivAt (fun t => energy model s.metricOps (q,coordinatePath p i t)) (s.velocity q p i) 0 := by
  let I := (s.metric q)⁻¹
  let v := I.mulVec p
  let w : Vec d := fun j => I j i
  let line := coordinatePath p i
  have hI : I.transpose = I := by dsimp [I]; rw [Matrix.transpose_nonsing_inv,provider_metric_symmetric]
  have hl (t : ℝ) : I.mulVec (line t) = fun k => v k+t*w k := by
    funext k
    simp only [Matrix.mulVec,dotProduct,line,coordinatePath,v,w,mul_add,Finset.sum_add_distrib,← mul_assoc]
    congr 1
    rw [show (∑ l, I k l * t * (if l = i then 1 else 0)) = I k i*t by simp [mul_ite]]
    ring
  have hv (k : Fin d) : HasDerivAt (fun t => I.mulVec (line t) k) (w k) 0 := by
    simp only [hl]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (w k)).const_add (v k)
  have hline (k : Fin d) : HasDerivAt (fun t => line t k) (if k = i then 1 else 0) 0 :=
    hasDerivAt_pi.mp (coordinate_path_derivative p i) k
  have hzero : line 0 = p := coordinate_path_zero p i
  have hq := HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) => (hline k).mul (hv k))
  have he : (∑ k, ((if k = i then 1 else 0) * v k + p k * w k)) = 2 * v i := by
    have hw : (∑ k, p k * w k) = v i := by
      simp only [v,w,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      have h := congrArg (fun M : DenseMat d => M i k) hI
      change I k i = I i k at h
      rw [h,mul_comm]
    rw [Finset.sum_add_distrib,hw]
    simp [ite_mul]
    ring
  have hkin : HasDerivAt (fun t => dot (line t) (I.mulVec (line t))) (2*v i) 0 := by
    have hv0 : I.mulVec (line 0) = v := by rw [hzero]
    have hq' : HasDerivAt (fun t => dot (line t) (I.mulVec (line t)))
        (∑ k, ((if k = i then 1 else 0) * v k + p k * w k)) 0 := by
      simpa only [Pi.mul_apply,hzero,hv0,dot] using hq
    rw [he] at hq'
    exact hq'
  have h := (hkin.div_const 2).const_add (-model.logDensity q + Real.log (s.metric q).det / 2)
  convert h using 1
  · rfl
  · change v i = 2 * v i / 2
    ring

theorem provider_force_even {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q p : Vec d) :
    s.force q (-p) = s.force q p := dense_force_even _ _ _ _

theorem provider_velocity_odd {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q p : Vec d) :
    s.velocity q (-p) = -s.velocity q p := dense_velocity_odd _ _

theorem provider_energy_flip {d : Nat} {model : Model d} (s : SoftAbsProvider model) (z : Phase (Vec d)) :
    energy model s.metricOps (flip z) = energy model s.metricOps z :=
  energy_flip model s.metricOps (provider_velocity_odd s) z

end AxiomInfer.Provider

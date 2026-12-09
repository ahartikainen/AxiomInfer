import AxiomInfer.MCMC.RMHMC.MatrixCalculus
import AxiomInfer.MCMC.RMHMC.MatrixCertificate
import AxiomInfer.MCMC.RMHMC.AutomaticRoot

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise Topology

/-- The actual matrix metric of the symmetric Hessian, independent of
which orthonormal eigenbasis is chosen. -/
noncomputable def denseSoftAbsMetric {d : Nat} (alpha : ℝ) (A : DenseMat d) : DenseMat d :=
  spectralFunction (softAbs alpha) A

theorem softabs_metric_det_positive {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (A : DenseMat d) (hA : A.IsHermitian) :
    0 < (denseSoftAbsMetric alpha A).det := by
  rw [denseSoftAbsMetric, spectral_function_witness _ hA _ _ (hermitian_spectral_witness hA), spectral_det]
  exact Finset.prod_pos fun i _ => softAbs_positive ha _

theorem softabs_metric_symmetric {d : Nat} (alpha : ℝ) (A : DenseMat d) (hA : A.IsHermitian) :
    (denseSoftAbsMetric alpha A).IsHermitian := by
  rw [denseSoftAbsMetric, spectral_function_witness _ hA _ _ (hermitian_spectral_witness hA)]
  exact spectral_compose_hermitian _ _

/-- Chain the spectral Frechet derivative through an actual symmetric
Hessian path. The path may pass through repeated eigenvalues. -/
theorem softabs_metric_path {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (A : ℝ → DenseMat d) (E : DenseMat d) (t : ℝ)
    (hA : ∀ x, (A x).IsHermitian) (hE : HasDerivAt A E t) :
    HasDerivAt (fun x => denseSoftAbsMetric alpha (A x))
      (spectralDifferential (hermitianBasis (hA t)) (hA t).eigenvalues (softAbs alpha) E) t := by
  have h := (softabs_symmetric_hasFDerivWithinAt alpha ha (A t) (hA t)).comp_hasFDerivAt t hE.hasFDerivAt
    (Filter.Eventually.of_forall hA)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, Function.comp_def, denseSoftAbsMetric] using h.hasDerivAt

/-- Quadratic energy of the actual inverse metric, with the momentum
held fixed along the position path. -/
theorem kinetic_path_derivative {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ) (p : Vec d)
    (hG : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (hd : (G t).det ≠ 0)
    (hs : (G t).transpose = G t) :
    HasDerivAt (fun x => dot p ((G x)⁻¹.mulVec p))
      (-dot ((G t)⁻¹.mulVec p) (D.mulVec ((G t)⁻¹.mulVec p))) t := by
  let I := (G t)⁻¹
  have hI : I.transpose = I := by rw [Matrix.transpose_nonsing_inv, hs]
  have hv (i : Fin d) : HasDerivAt (fun x => (G x)⁻¹.mulVec p i) (((-I * D * I).mulVec p) i) t := by
    simpa only [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum (u := Finset.univ)
      (fun j (_ : j ∈ Finset.univ) => (matrix_inverse_path G D t hG hd i j).mul_const (p j))
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) => (hv i).const_mul (p i))
  have he : dot p ((-I * D * I).mulVec p) = -dot (I.mulVec p) (D.mulVec (I.mulVec p)) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change dotProduct p (-(I.mulVec (D.mulVec (I.mulVec p)))) = -dotProduct (I.mulVec p) (D.mulVec (I.mulVec p))
    rw [dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hI]
  change HasDerivAt (fun x => dot p ((G x)⁻¹.mulVec p)) (dot p ((-I * D * I).mulVec p)) t at h
  rw [he] at h
  exact h

/-- Derivative of the actual Hamiltonian along one coordinate path of
its model Hessian, including logdet and kinetic differentiation. -/
theorem softabs_hamiltonian_path {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (A : ℝ → DenseMat d) (E : DenseMat d)
    (logp : ℝ → ℝ) (g t : ℝ) (p : Vec d) (hA : ∀ x, (A x).IsHermitian) (hE : HasDerivAt A E t)
    (hl : HasDerivAt logp g t) :
    let G := fun x => denseSoftAbsMetric alpha (A x)
    let D := spectralDifferential (hermitianBasis (hA t)) (hA t).eigenvalues (softAbs alpha) E
    let v := (G t)⁻¹.mulVec p
    HasDerivAt (fun x => -logp x+Real.log (G x).det/2+dot p ((G x)⁻¹.mulVec p)/2)
      (-g+(∑ i, ((G t)⁻¹*D) i i)/2-dot v (D.mulVec v)/2) t := by
  dsimp only
  let G := fun x => denseSoftAbsMetric alpha (A x)
  let D := spectralDifferential (hermitianBasis (hA t)) (hA t).eigenvalues (softAbs alpha) E
  have hG : HasDerivAt G D t := softabs_metric_path alpha ha A E t hA hE
  have hg : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t :=
    fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hG i) j
  have hd : 0 < (G t).det := softabs_metric_det_positive alpha ha _ (hA t)
  have hs : (G t).transpose = G t := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (softabs_metric_symmetric alpha _ (hA t)).eq
  have hk := kinetic_path_derivative G D t p hg hd.ne' hs
  have H := (hl.neg.add ((matrix_logdet_path G D t hg hd).div_const 2)).add (hk.div_const 2)
  convert H using 1
  ring

/-- Both parities are derived from the actual dense force expression.
They do not require any additional assumptions on the metric entries. -/
theorem dense_force_even {d : Nat} (g : Vec d) (I : DenseMat d) (D : Fin d → DenseMat d) (p : Vec d) :
    denseForceFormula g I D (-p) = denseForceFormula g I D p := by
  funext i
  simp [denseForceFormula, Matrix.mulVec_neg, dot, Pi.neg_apply]

theorem dense_velocity_odd {d : Nat} (I : DenseMat d) (p : Vec d) : I.mulVec (-p) = -(I.mulVec p) := by
  exact Matrix.mulVec_neg _ _

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.CoupledDenseBox
import AxiomInfer.MCMC.RMHMC.HamiltonianCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise Topology

theorem coupled_metric_det_pos {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) (q : Vec d) :
    0 < (coupledMetric e alpha q).det :=
  softabs_metric_det_positive alpha ha _ (coupled_hessian_hermitian e q)

theorem coupled_metric_transpose {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) :
    (coupledMetric e alpha q).transpose = coupledMetric e alpha q := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,denseSoftAbsMetric,coupledMetric,coupledMatrix] using
    (softabs_metric_symmetric alpha _ (coupled_hessian_hermitian e q)).eq

theorem coupled_potential_coordinate_derivative {d : Nat} (e : MultiPoly d) (q : Vec d) (i : Fin d) :
    HasDerivAt (fun t => e.eval (coupledCoordinatePath q i t)) ((e.diff i).eval q) 0 := by
  have h := (multi_poly_derivative e q).comp_hasDerivAt_of_eq 0
    (coupled_coordinate_path_derivative q i) (coupled_coordinate_path_zero q i).symm
  have he : multiPolyLinear e q (fun j => if j = i then 1 else 0) = (e.diff i).eval q := by
    rw [multi_poly_linear_apply]
    simp [mul_ite]
  rw [he] at h
  exact h

/-- The force from the same model is the derivative of its actual
Hamiltonian, not an independently specified algebraic oracle. -/
theorem coupled_energy_position_derivative {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha)
    (q r : Vec d) (i : Fin d) :
    HasDerivAt (fun t => coupledDenseEnergy e alpha (coupledCoordinatePath q i t) r)
      (coupledDenseForce e alpha q r i) 0 := by
  let G := fun t => coupledMetric e alpha (coupledCoordinatePath q i t)
  let D := coupledMetricPartial e alpha q i
  have h0 : G 0 = coupledMetric e alpha q := by simp [G,coupled_coordinate_path_zero]
  have hg : ∀ j k, HasDerivAt (fun t => G t j k) (D j k) 0 :=
    fun j k => hasDerivAt_pi.mp (hasDerivAt_pi.mp (coupled_metric_path_derivative e alpha ha q i) j) k
  have hd : 0 < (G 0).det := by rw [h0]; exact coupled_metric_det_pos e alpha ha q
  have hs : (G 0).transpose = G 0 := by rw [h0]; exact coupled_metric_transpose e alpha q
  have h := ((coupled_potential_coordinate_derivative e q i).add
    ((matrix_logdet_path G D 0 hg hd).div_const 2)).add
      ((kinetic_path_derivative G D 0 r hg hd.ne' hs).div_const 2)
  rw [h0] at h
  convert h using 1
  · rfl
  · unfold coupledDenseForce denseForceFormula coupledGradient
    dsimp only [D]
    ring

/-- The velocity is the actual momentum derivative of the same energy.
Symmetry is derived from the model's positive SoftAbs metric. -/
theorem coupled_energy_momentum_derivative {d : Nat} (e : MultiPoly d) (alpha : ℝ)
    (q r : Vec d) (i : Fin d) :
    HasDerivAt (fun t => coupledDenseEnergy e alpha q (coupledCoordinatePath r i t))
      (coupledDenseVelocity e alpha q r i) 0 := by
  let I := (coupledMetric e alpha q)⁻¹
  let v := I.mulVec r
  let w : Vec d := fun j => I j i
  let line := coupledCoordinatePath r i
  have hI : I.transpose = I := by dsimp [I]; rw [Matrix.transpose_nonsing_inv,coupled_metric_transpose]
  have hl (t : ℝ) : I.mulVec (line t) = fun k => v k+t*w k := by
    funext k
    simp only [Matrix.mulVec,dotProduct,line,coupledCoordinatePath,v,w,mul_add,Finset.sum_add_distrib,← mul_assoc]
    congr 1
    rw [show (∑ l, I k l * t * (if l = i then 1 else 0)) = I k i*t by simp [mul_ite]]
    ring
  have hv (k : Fin d) : HasDerivAt (fun t => I.mulVec (line t) k) (w k) 0 := by
    simp only [hl]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (w k)).const_add (v k)
  have hline (k : Fin d) : HasDerivAt (fun t => line t k) (if k = i then 1 else 0) 0 :=
    hasDerivAt_pi.mp (coupled_coordinate_path_derivative r i) k
  have hzero : line 0 = r := coupled_coordinate_path_zero r i
  have hq := HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) => (hline k).mul (hv k))
  have he : (∑ k, ((if k = i then 1 else 0) * v k + r k * w k)) = 2 * v i := by
    have hw : (∑ k, r k * w k) = v i := by
      simp only [v,w,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      have h := congrArg (fun M : DenseMat d => M i k) hI
      change I k i = I i k at h
      rw [h,mul_comm]
    rw [Finset.sum_add_distrib,hw]
    simp [ite_mul] <;> ring
  have hkin : HasDerivAt (fun t => dot (line t) (I.mulVec (line t))) (2*v i) 0 := by
    have hv0 : I.mulVec (line 0) = v := by rw [hzero]
    have hq' : HasDerivAt (fun t => dot (line t) (I.mulVec (line t)))
        (∑ k, ((if k = i then 1 else 0) * v k + r k * w k)) 0 := by
      simpa only [Pi.mul_apply,hzero,hv0,dot] using hq
    rw [he] at hq'
    exact hq'
  have h := (hkin.div_const 2).const_add (e.eval q + Real.log (coupledMetric e alpha q).det / 2)
  convert h using 1
  · rfl
  · change v i = 2 * v i / 2
    ring

/-- Full Fréchet differentiability is needed for the root contraction
checker. Coordinate derivatives alone would not suffice. -/
theorem coupled_metric_differentiableAt {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) (q : Vec d) :
    DifferentiableAt ℝ (coupledMetric e alpha) q := by
  have h := symmetric_spectral_hasFDerivWithinAt (softAbs alpha) (softAbs_differentiable alpha ha)
    (coupledMatrix e q) (coupled_hessian_hermitian e q) _ _ (hermitian_spectral_witness (coupled_hessian_hermitian e q))
  have hA : HasFDerivAt (coupledMatrix e) (coupledHessianLinear e q) q := coupled_hessian_derivative e q
  exact (h.comp_hasFDerivAt q hA (Filter.Eventually.of_forall fun x => coupled_hessian_hermitian e x)).differentiableAt

end AxiomInfer.RMHMC

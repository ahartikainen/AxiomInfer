import AxiomInfer.MCMC.RMHMC.CoupledHamiltonianDerivatives
import AxiomInfer.MCMC.RMHMC.ImplicitJacobian
import AxiomInfer.MCMC.RMHMC.ResidualDerivativeBox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise Topology

/-- The determinant is differentiable as a polynomial of the matrix
entries; the input may depend on all position coordinates. -/
theorem model_matrix_det_differentiable {d : Nat} (G : Vec d → DenseMat d) (q : Vec d)
    (hG : DifferentiableAt ℝ G q) : DifferentiableAt ℝ (fun x => (G x).det) q :=
  ((determinantCML (d := d)).hasFDerivAt (G q)).differentiableAt.comp q hG

theorem model_matrix_inverse_entry_differentiable {d : Nat} (G : Vec d → DenseMat d) (q : Vec d)
    (hG : DifferentiableAt ℝ G q) (hn : (G q).det ≠ 0) (i j : Fin d) :
    DifferentiableAt ℝ (fun x => (G x)⁻¹ i j) q := by
  have hentry (k l : Fin d) : DifferentiableAt ℝ (fun x => G x k l) q :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hG k) l
  have hadj : DifferentiableAt ℝ (fun x => (G x).adjugate i j) q := by
    simp_rw [Matrix.adjugate_apply]
    apply model_matrix_det_differentiable
    apply differentiableAt_pi.mpr
    intro k
    apply differentiableAt_pi.mpr
    intro l
    by_cases hk : k = j
    · subst k
      simpa [Matrix.updateRow_apply] using (differentiableAt_const (Pi.single i (1:ℝ) l) :
        DifferentiableAt ℝ (fun _ : Vec d => Pi.single i (1:ℝ) l) q)
    · simpa [Matrix.updateRow_apply,hk] using hentry k l
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((model_matrix_det_differentiable G q hG).inv hn).mul hadj

/-- No differentiability of the eigenvectors is assumed. The actual
velocity is differentiable in the full position vector. -/
theorem coupled_velocity_position_differentiable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha)
    (r x : Vec d) : DifferentiableAt ℝ (fun q => coupledDenseVelocity e alpha q r) x := by
  apply differentiableAt_pi.mpr
  intro i
  unfold coupledDenseVelocity Matrix.mulVec dotProduct
  exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    (model_matrix_inverse_entry_differentiable (coupledMetric e alpha) x
      (coupled_metric_differentiableAt e alpha ha x) (coupled_metric_det_pos e alpha ha x).ne' i j).mul_const (r j))

theorem dense_force_momentum_differentiable {d : Nat} (g : Vec d) (I : DenseMat d) (D : Fin d → DenseMat d)
    (r : Vec d) : DifferentiableAt ℝ (denseForceFormula g I D) r := by
  have hv (i : Fin d) : DifferentiableAt ℝ (fun x : Vec d => I.mulVec x i) r := by
    unfold Matrix.mulVec dotProduct
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      ((ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ).differentiableAt).const_mul (I i j))
  have hd (i k : Fin d) : DifferentiableAt ℝ (fun x : Vec d => (D i).mulVec (I.mulVec x) k) r := by
    unfold Matrix.mulVec dotProduct
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      (hv j).const_mul (D i k j))
  apply differentiableAt_pi.mpr
  intro i
  have hq : DifferentiableAt ℝ (fun x : Vec d => dot (I.mulVec x) ((D i).mulVec (I.mulVec x))) r := by
    unfold dot
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) => (hv j).mul (hd i j))
  have hh : DifferentiableAt ℝ (fun x : Vec d => dot (I.mulVec x) ((D i).mulVec (I.mulVec x)) / (2 : ℝ)) r :=
    by simpa only [div_eq_mul_inv] using hq.mul_const (2 : ℝ)⁻¹
  exact hh.const_sub (-g i+(∑ j,(I*D i) j j)/2)

theorem coupled_kick_map_differentiable {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (q p r : Vec d) :
    DifferentiableAt ℝ (kickMap (coupledDenseForce e alpha) eps q p) r := by
  apply differentiableAt_pi.mpr
  intro i
  have h := differentiableAt_pi.mp (dense_force_momentum_differentiable (coupledGradient e q)
    (coupledMetric e alpha q)⁻¹ (coupledMetricPartial e alpha q) r) i
  exact (h.const_mul (eps/2)).const_sub (p i)

theorem coupled_drift_map_differentiable {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (q r x : Vec d) : DifferentiableAt ℝ (driftMap (coupledDenseVelocity e alpha) eps q r) x := by
  apply differentiableAt_pi.mpr
  intro i
  have h := differentiableAt_pi.mp (coupled_velocity_position_differentiable e alpha ha r x) i
  exact ((h.const_add (coupledDenseVelocity e alpha q r i)).const_mul (eps/2)).const_add (q i)

/-- Identify entries of the full Frechet derivative by its action on
coordinate lines. This uses full differentiability, not just partials. -/
theorem coupled_kick_fderiv_entry {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (q p r : Vec d) (i j : Fin d) :
    fderiv ℝ (kickMap (coupledDenseForce e alpha) eps q p) r (Pi.single j (1:ℝ)) i =
      kickJacobianEntry eps (coupledMetric e alpha q)⁻¹ (coupledMetricPartial e alpha q) r i j := by
  have h := (coupled_kick_map_differentiable e alpha eps q p r).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (coupled_coordinate_path_derivative r j) (coupled_coordinate_path_zero r j).symm
  have hpath := kick_momentum_path eps (coupledGradient e q) p r (coupledMetric e alpha q)⁻¹
    (coupledMetricPartial e alpha q) i j
  have hh := (hasDerivAt_pi.mp h i).unique hpath
  have he : (fun k : Fin d => if k = j then (1:ℝ) else 0) = Pi.single j (1:ℝ) := by
    funext k; by_cases hk : k = j <;> simp [hk]
  simpa only [he] using hh

theorem coupled_drift_fderiv_entry {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (q r x : Vec d) (i j : Fin d) :
    fderiv ℝ (driftMap (coupledDenseVelocity e alpha) eps q r) x (Pi.single j (1:ℝ)) i =
      driftJacobianEntry eps (coupledMetric e alpha x)⁻¹ (coupledMetricPartial e alpha x) r i j := by
  let G := fun t => coupledMetric e alpha (coupledCoordinatePath x j t)
  let D := coupledMetricPartial e alpha x j
  have h0 : G 0 = coupledMetric e alpha x := by simp [G,coupled_coordinate_path_zero]
  have hG : ∀ k l, HasDerivAt (fun t => G t k l) (D k l) 0 :=
    fun k l => hasDerivAt_pi.mp (hasDerivAt_pi.mp (coupled_metric_path_derivative e alpha ha x j) k) l
  have hn : (G 0).det ≠ 0 := by rw [h0]; exact (coupled_metric_det_pos e alpha ha x).ne'
  have hpath := drift_position_path eps G D 0 q (coupledDenseVelocity e alpha q r) r hG hn i
  rw [h0] at hpath
  have h := (coupled_drift_map_differentiable e alpha eps ha q r x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (coupled_coordinate_path_derivative x j) (coupled_coordinate_path_zero x j).symm
  have hh := (hasDerivAt_pi.mp h i).unique hpath
  have he : (fun k : Fin d => if k = j then (1:ℝ) else 0) = Pi.single j (1:ℝ) := by
    funext k; by_cases hk : k = j <;> simp [hk]
  simpa only [he,driftJacobianEntry,D] using hh

/-- Refine the previous whole-box metric partials by intersection with
residual-aware bounds. The exact-witness branch remains available. -/
def coupledRefinedMetricPartials {d : Nat} (bits terms parts : Nat) (alpha : ℚ)
    (e : MultiPoly d) (qb : BoxVec d) (rs : List (Rotation d)) : Fin d → BoxMat d :=
  let b := coupledDerivativeBox e qb
  let c := wholeBoxSpectralCandidate b.hessian rs
  fun i j k => intersectDerivativeBox
    (checkedMetricPartialBox bits terms parts alpha b.hessian (fun l m => b.third l m i) c j k)
    (residualAwareMetricDerivativeBox terms parts alpha b.hessian (fun l m => b.third l m i) c j k)

theorem coupled_refined_metric_partials_sound {d : Nat} (bits terms parts : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (e : MultiPoly d) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q) (rs : List (Rotation d)) (i : Fin d) :
    matContains (coupledRefinedMetricPartials bits terms parts alpha e qb rs i) (coupledMetricPartial e (alpha : ℝ) q i) := by
  let b := coupledDerivativeBox e qb
  let c := wholeBoxSpectralCandidate b.hessian rs
  have hd := coupled_derivative_box_sound e qb q hq
  have h1 := checked_coupled_metric_partial_box_sound bits terms parts alpha ha e qb q hq i c
  have h2 := residual_aware_metric_derivative_box_sound terms parts alpha ha b.hessian (fun j k => b.third j k i)
    (coupledMatrix e q) (coupledMatrixPartial e q i) hd.2.2.1 (fun j k => hd.2.2.2 j k i)
    (coupled_hessian_hermitian e q) c
  exact fun j k => intersect_derivative_box_sound _ _ _ (h1 j k) (h2 j k)

structure CoupledDenseConfig (d : Nat) where
  bits : Nat
  terms : Nat
  parts : Nat
  fuel : Nat
  alpha : ℚ
  rotations : List (Rotation d)

def coupledConfigPhase {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (q r : BoxVec d) : Option (CoupledDensePhaseBox d) :=
  coupledDensePhaseBox c.bits c.terms c.parts c.fuel c.alpha e q r c.rotations

def coupledConfigPartials {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (q : BoxVec d) : Fin d → BoxMat d :=
  coupledRefinedMetricPartials c.bits c.terms c.parts c.alpha e q c.rotations

def coupledKickJacobianBox {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) : RootJacobian d :=
  fun q _ r => (coupledConfigPhase c e q r).map fun o =>
    boxKickJacobian c.bits eps o.inverse (coupledConfigPartials c e q) r

def coupledDriftJacobianBox {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) : RootJacobian d :=
  fun _ r x => (coupledConfigPhase c e x r).map fun o =>
    boxDriftJacobian c.bits eps o.inverse (coupledConfigPartials c e x) r

/-- Actual whole-region kick Jacobian contract for the existing
contraction checker. The output is None if metric inversion fails. -/
theorem coupled_kick_jacobian_valid {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) (ha : 0 < c.alpha) :
    AutomaticJacobianValid (kickMap (coupledDenseForce e (c.alpha : ℝ)) (eps : ℝ)) (coupledKickJacobianBox c e eps) := by
  intro a b x y hx hy
  refine ⟨fun r => fderiv ℝ (kickMap (coupledDenseForce e (c.alpha : ℝ)) (eps : ℝ) x y) r,
    fun r => (coupled_kick_map_differentiable e (c.alpha : ℝ) (eps : ℝ) x y r).hasFDerivAt,?_⟩
  intro rb out r hr ho
  unfold coupledKickJacobianBox at ho
  cases h : coupledConfigPhase c e a rb with
  | none => simp [h] at ho
  | some o =>
    simp [h] at ho
    rw [← ho]
    have hp := coupled_dense_phase_box_sound c.bits c.terms c.parts c.fuel c.alpha ha e a rb x r hx hr c.rotations o h
    have hd := fun i => coupled_refined_metric_partials_sound c.bits c.terms c.parts c.alpha ha e a x hx c.rotations i
    intro i j
    rw [coupled_kick_fderiv_entry]
    exact box_kick_jacobian_sound c.bits eps o.inverse (coupledConfigPartials c e a) rb
      (coupledMetric e (c.alpha : ℝ) x)⁻¹ (coupledMetricPartial e (c.alpha : ℝ) x) r hp.2.1 hd hr i j

/-- Actual whole-region drift Jacobian contract, with the old position
fixed and the candidate position ranging over the root region. -/
theorem coupled_drift_jacobian_valid {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) (ha : 0 < c.alpha) :
    AutomaticJacobianValid (driftMap (coupledDenseVelocity e (c.alpha : ℝ)) (eps : ℝ)) (coupledDriftJacobianBox c e eps) := by
  intro a b x y hx hy
  have ha' : (0:ℝ) < c.alpha := by exact_mod_cast ha
  refine ⟨fun q => fderiv ℝ (driftMap (coupledDenseVelocity e (c.alpha : ℝ)) (eps : ℝ) x y) q,
    fun q => (coupled_drift_map_differentiable e (c.alpha : ℝ) (eps : ℝ) ha' x y q).hasFDerivAt,?_⟩
  intro qb out q hq ho
  unfold coupledDriftJacobianBox at ho
  cases h : coupledConfigPhase c e qb b with
  | none => simp [h] at ho
  | some o =>
    simp [h] at ho
    rw [← ho]
    have hp := coupled_dense_phase_box_sound c.bits c.terms c.parts c.fuel c.alpha ha e qb b q y hq hy c.rotations o h
    have hd := fun i => coupled_refined_metric_partials_sound c.bits c.terms c.parts c.alpha ha e qb q hq c.rotations i
    intro i j
    rw [coupled_drift_fderiv_entry e _ _ ha']
    exact box_drift_jacobian_sound c.bits eps o.inverse (coupledConfigPartials c e qb) b
      (coupledMetric e (c.alpha : ℝ) q)⁻¹ (coupledMetricPartial e (c.alpha : ℝ) q) y hp.2.1 hd hy i j

/-- Reuse the certified inverse but recompute the force with the
refined metric partials. Failure remains an explicit Option.none. -/
def coupledConfigForce {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (q r : BoxVec d) : Option (BoxVec d) :=
  (coupledConfigPhase c e q r).map fun o =>
    (boxDenseForce c.bits (coupledDerivativeBox e q).gradient o.inverse (coupledConfigPartials c e q) r).1

def coupledConfigVelocity {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (q r : BoxVec d) : Option (BoxVec d) :=
  (coupledConfigPhase c e q r).map CoupledDensePhaseBox.velocity

theorem coupled_config_force_oracle {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (ha : 0 < c.alpha) :
    RootOracle (coupledDenseForce e (c.alpha : ℝ)) (coupledConfigForce c e) := by
  intro a b x y out hx hy ho
  unfold coupledConfigForce at ho
  cases h : coupledConfigPhase c e a b with
  | none => simp [h] at ho
  | some o =>
    simp [h] at ho
    rw [← ho]
    have hp := coupled_dense_phase_box_sound c.bits c.terms c.parts c.fuel c.alpha ha e a b x y hx hy c.rotations o h
    have hd := fun i => coupled_refined_metric_partials_sound c.bits c.terms c.parts c.alpha ha e a x hx c.rotations i
    exact (box_dense_force_sound c.bits (coupledDerivativeBox e a).gradient b o.inverse (coupledConfigPartials c e a)
      (coupledGradient e x) y (coupledMetric e (c.alpha : ℝ) x)⁻¹ (coupledMetricPartial e (c.alpha : ℝ) x)
      (coupled_derivative_box_sound e a x hx).2.1 hy hp.2.1 hd).1

theorem coupled_config_velocity_oracle {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (ha : 0 < c.alpha) :
    RootOracle (coupledDenseVelocity e (c.alpha : ℝ)) (coupledConfigVelocity c e) := by
  intro a b x y out hx hy ho
  unfold coupledConfigVelocity at ho
  cases h : coupledConfigPhase c e a b with
  | none => simp [h] at ho
  | some o =>
    simp [h] at ho
    rw [← ho]
    exact (coupled_dense_phase_box_sound c.bits c.terms c.parts c.fuel c.alpha ha e a b x y hx hy c.rotations o h).2.2.2.2.1

end AxiomInfer.RMHMC

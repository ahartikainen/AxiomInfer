import AxiomInfer.MCMC.RMHMC.HamiltonianCalculus
import AxiomInfer.MCMC.RMHMC.AutomaticTrajectory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise Topology

/-- The directional derivative of force with respect to momentum only.
This derivative needs no second derivative of the metric. Both terms
are retained, so even a nonsymmetric supplied matrix D is handled. -/
noncomputable def kickJacobianEntry {d : Nat} (eps : ℝ) (I : DenseMat d)
    (D : Fin d → DenseMat d) (r : Vec d) (i j : Fin d) : ℝ :=
  let v := I.mulVec r
  let w := fun k => I k j
  eps/4*(dot w ((D i).mulVec v)+dot v ((D i).mulVec w))

/-- Position derivative of the drift map. The old position is held fixed.
The velocity uses the inverse of the SAME metric. -/
noncomputable def driftJacobianEntry {d : Nat} (eps : ℝ) (I : DenseMat d)
    (D : Fin d → DenseMat d) (r : Vec d) (i j : Fin d) : ℝ :=
  -eps/2*(I.mulVec ((D j).mulVec (I.mulVec r))) i

/-- Numerical whole-domain Jacobians can use any certified inverse and
metric derivative enclosures. No numerical differencing is involved. -/
def boxKickJacobian {d : Nat} (p : Nat) (eps : ℚ) (I : BoxMat d)
    (D : Fin d → BoxMat d) (r : BoxVec d) : BoxMat d := fun i j =>
  let v := matrixVector p I r
  let w := fun k => I k j
  (RatInterval.point (eps/4)).mul ((vectorDot p w (matrixVector p (D i) v)).add
    (vectorDot p v (matrixVector p (D i) w)))

def boxDriftJacobian {d : Nat} (p : Nat) (eps : ℚ) (I : BoxMat d)
    (D : Fin d → BoxMat d) (r : BoxVec d) : BoxMat d := fun i j =>
  (RatInterval.point (-eps/2)).mul (matrixVector p I (matrixVector p (D j) (matrixVector p I r)) i)

theorem box_kick_jacobian_sound {d : Nat} (p : Nat) (eps : ℚ) (ib : BoxMat d)
    (db : Fin d → BoxMat d) (rb : BoxVec d) (I : DenseMat d) (D : Fin d → DenseMat d) (r : Vec d)
    (hi : matContains ib I) (hd : ∀ i, matContains (db i) (D i)) (hr : boxContains rb r) :
    ∀ i j, Contains (boxKickJacobian p eps ib db rb i j).real (kickJacobianEntry (eps : ℝ) I D r i j) := by
  intro i j
  have hv := matrix_vector_sound p _ _ _ _ hi hr
  have hw : boxContains (fun k => ib k j) (fun k => I k j) := fun k => hi k j
  have h1 := vector_dot_sound p _ _ _ _ hw (matrix_vector_sound p _ _ _ _ (hd i) hv)
  have h2 := vector_dot_sound p _ _ _ _ hv (matrix_vector_sound p _ _ _ _ (hd i) hw)
  have hs : Contains (RatInterval.point (eps/4)).real ((eps : ℝ)/4) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rat_point_sound (eps/4)
  exact rat_mul_sound _ _ _ _ hs (rat_add_sound _ _ _ _ h1 h2)

theorem box_drift_jacobian_sound {d : Nat} (p : Nat) (eps : ℚ) (ib : BoxMat d)
    (db : Fin d → BoxMat d) (rb : BoxVec d) (I : DenseMat d) (D : Fin d → DenseMat d) (r : Vec d)
    (hi : matContains ib I) (hd : ∀ i, matContains (db i) (D i)) (hr : boxContains rb r) :
    ∀ i j, Contains (boxDriftJacobian p eps ib db rb i j).real (driftJacobianEntry (eps : ℝ) I D r i j) := by
  intro i j
  have hv := matrix_vector_sound p _ _ _ _ hi hr
  have h2 := matrix_vector_sound p _ _ _ _ (hd j) hv
  have h3 := matrix_vector_sound p _ _ _ _ hi h2
  have hs : Contains (RatInterval.point (-eps/2)).real (-(eps : ℝ)/2) := by
    simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using rat_point_sound (-eps/2)
  exact rat_mul_sound _ _ _ _ hs (h3 i)

/-- Actual velocity derivative along a differentiable nonsingular matrix
path. In contrast with a supplied velocity derivative contract, this
uses the proved inverse derivative of Matrix.inv itself. -/
theorem velocity_path_derivative {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ) (r : Vec d)
    (hG : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (hn : (G t).det ≠ 0) (i : Fin d) :
    HasDerivAt (fun x => (G x)⁻¹.mulVec r i) (-((G t)⁻¹.mulVec (D.mulVec ((G t)⁻¹.mulVec r))) i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    (matrix_inverse_path G D t hG hn i j).mul_const (r j))
  have h' : HasDerivAt (fun x => (G x)⁻¹.mulVec r i) (((-(G t)⁻¹ * D * (G t)⁻¹).mulVec r) i) t := by
    simpa only [Matrix.mulVec, dotProduct] using h
  rw [Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Pi.neg_apply] at h'
  exact h'

/-- A fixed-position momentum line gives the actual kick derivative.
The exact path starts at r, not a perturbed numerical root. -/
theorem kick_momentum_path {d : Nat} (eps : ℝ) (g p r : Vec d) (I : DenseMat d)
    (D : Fin d → DenseMat d) (i j : Fin d) :
    HasDerivAt (fun t => p i-eps/2*denseForceFormula g I D (fun k => r k+t*(if k = j then 1 else 0)) i)
      (kickJacobianEntry eps I D r i j) 0 := by
  let v := I.mulVec r
  let w : Vec d := fun k => I k j
  let line : ℝ → Vec d := fun t k => r k+t*(if k = j then 1 else 0)
  have hl (t : ℝ) : I.mulVec (line t) = fun k => v k+t*w k := by
    funext k
    simp only [Matrix.mulVec, dotProduct,line,v,w,mul_add,Finset.sum_add_distrib,← mul_assoc]
    congr 1
    rw [show (∑ l, I k l * t * (if l = j then 1 else 0)) = I k j*t by simp [mul_ite]]
    ring
  have hv (k : Fin d) : HasDerivAt (fun t => I.mulVec (line t) k) (w k) 0 := by
    simp only [hl]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (w k)).const_add (v k)
  have hd (k : Fin d) : HasDerivAt (fun t => (D i).mulVec (I.mulVec (line t)) k) ((D i).mulVec w k) 0 := by
    simpa only [Matrix.mulVec,dotProduct] using HasDerivAt.fun_sum (u := Finset.univ)
      (fun l (_ : l ∈ Finset.univ) => (hv l).const_mul (D i k l))
  have h0 : I.mulVec (line 0) = v := by simp [hl]
  have hq := HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) => (hv k).mul (hd k))
  have hquad : HasDerivAt (fun t => dot (I.mulVec (line t)) ((D i).mulVec (I.mulVec (line t))))
      (dot v ((D i).mulVec w)+dot w ((D i).mulVec v)) 0 := by
    simpa only [Pi.mul_apply,h0,dot,Finset.sum_add_distrib,add_comm] using hq
  have hf := (hasDerivAt_const (0:ℝ) (-g i+(∑ k,(I*D i) k k)/2)).sub (hquad.div_const 2)
  have hk := (hasDerivAt_const (0:ℝ) (p i)).sub (hf.const_mul (eps/2))
  convert hk using 1
  · rfl
  · unfold kickJacobianEntry
    dsimp only [v,w]
    ring

/-- The actual drift map along a position coordinate path. The path's
metric derivative comes from the SoftAbs spectral chain rule. -/
theorem drift_position_path {d : Nat} (eps : ℝ) (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (q oldVelocity r : Vec d) (hG : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t)
    (hn : (G t).det ≠ 0) (i : Fin d) :
    HasDerivAt (fun x => q i+eps/2*(oldVelocity i+(G x)⁻¹.mulVec r i))
      (-eps/2*((G t)⁻¹.mulVec (D.mulVec ((G t)⁻¹.mulVec r))) i) t := by
  have h := (((velocity_path_derivative G D t r hG hn i).const_add (oldVelocity i)).const_mul (eps/2)).const_add (q i)
  convert h using 1 <;> ring

end AxiomInfer.RMHMC

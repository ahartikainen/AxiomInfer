import AxiomInfer.MCMC.RMHMC.GeneralizedLeapfrog
import AxiomInfer.MCMC.HMC.Symplectic
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.HMC

/-- The two mixed Hessian blocks must be transposes of each other under
 the coordinate pairing, not merely independently supplied Jacobians. -/
def MixedAdjoint {d : Nat} (B Bt : Vec d →L[ℝ] Vec d) : Prop :=
  ∀ x y, dot x (B y) = dot (Bt x) y

theorem dot_scale_left {d : Nat} (a : ℝ) (x y : Vec d) : dot (a • x) y = a * dot x y := by
  simp [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_scale_right {d : Nat} (a : ℝ) (x y : Vec d) : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_scale_left, dot_comm y x]

theorem dot_sub_left {d : Nat} (x y z : Vec d) : dot (x-y) z = dot x z-dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right {d : Nat} (x y z : Vec d) : dot x (y-z) = dot x y-dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- Exact differential equations for one generalized leapfrog step.
 r is the implicit half momentum, Q the implicit new position and P
 the final momentum. The two endpoint Hessian blocks can differ. -/
structure TangentStep (d : Nat) (h : ℝ)
    (A B Bt C A' B' Bt' C' : Vec d →L[ℝ] Vec d) where
  q : Vec d
  p : Vec d
  r : Vec d
  Q : Vec d
  P : Vec d
  kick : p = r + h • (A q + B r)
  drift : Q = q + h • (Bt q + C r + Bt' Q + C' r)
  finish : P = r - h • (A' Q + B' r)

/-- Algebraic symplecticity of the actual generalized leapfrog tangent
 equations. No assumption of exact energy conservation is used. -/
theorem generalized_tangent_symplectic {d : Nat} (h : ℝ)
    (A B Bt C A' B' Bt' C' : Vec d →L[ℝ] Vec d)
    (sA : SymmetricDerivative A) (sA' : SymmetricDerivative A')
    (sC : SymmetricDerivative C) (sC' : SymmetricDerivative C')
    (sB : MixedAdjoint B Bt) (sB' : MixedAdjoint B' Bt')
    (u v : TangentStep d h A B Bt C A' B' Bt' C') :
    omega (u.Q,u.P) (v.Q,v.P) = omega (u.q,u.p) (v.q,v.p) := by
  have hkick : omega (u.q,u.p) (v.q,v.p) =
      dot (u.q+h • Bt u.q) v.r - dot (v.q+h • Bt v.q) u.r := by
    unfold omega
    dsimp only
    rw [u.kick, v.kick]
    simp only [dot_add_right, dot_add_left, dot_scale_right, dot_scale_left]
    rw [sA u.q v.q, sB u.q v.r, sB v.q u.r]
    ring
  have hfinish : omega (u.Q,u.P) (v.Q,v.P) =
      dot (u.Q-h • Bt' u.Q) v.r - dot (v.Q-h • Bt' v.Q) u.r := by
    unfold omega
    dsimp only
    rw [u.finish, v.finish]
    simp only [dot_sub_right, dot_sub_left, dot_add_right, dot_scale_right, dot_scale_left]
    rw [sA' u.Q v.Q, sB' u.Q v.r, sB' v.Q u.r]
    ring
  have hdrift (t : TangentStep d h A B Bt C A' B' Bt' C') :
      t.Q-h • Bt' t.Q = t.q+h • (Bt t.q+C t.r+C' t.r) := by
    -- Substitute only the occurrence outside Bt'; the implicit right
    -- hand side still refers to the same solved Q.
    calc
      _ = (t.q+h • (Bt t.q+C t.r+Bt' t.Q+C' t.r))-h • Bt' t.Q := congrArg (fun x => x-h • Bt' t.Q) t.drift
      _ = _ := by
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  rw [hkick, hfinish, hdrift u, hdrift v]
  simp only [dot_add_left, dot_scale_left]
  rw [dot_comm (C u.r) v.r, dot_comm (C v.r) u.r, sC v.r u.r,
    dot_comm (C' u.r) v.r, dot_comm (C' v.r) u.r, sC' v.r u.r]
  ring

/-- A derivative of the actual step which satisfies the tangent equations
 preserves omega. Derivative existence and the equations must still be
 discharged for the implicit solver and the chosen metric. -/
theorem generalized_derivative_symplectic {d : Nat} (h : ℝ)
    (A B Bt C A' B' Bt' C' : Vec d →L[ℝ] Vec d)
    (sA : SymmetricDerivative A) (sA' : SymmetricDerivative A')
    (sC : SymmetricDerivative C) (sC' : SymmetricDerivative C')
    (sB : MixedAdjoint B Bt) (sB' : MixedAdjoint B' Bt')
    (D : Phase (Vec d) →L[ℝ] Phase (Vec d))
    (tangent : ∀ u, ∃ t : TangentStep d h A B Bt C A' B' Bt' C',
      (t.q,t.p) = u ∧ (t.Q,t.P) = D u) : PreservesOmega D := by
  intro u v
  obtain ⟨tu, hu, hDu⟩ := tangent u
  obtain ⟨tv, hv, hDv⟩ := tangent v
  rw [← hDu, ← hDv, ← hu, ← hv]
  exact generalized_tangent_symplectic h A B Bt C A' B' Bt' C' sA sA' sC sC' sB sB' tu tv

end AxiomInfer.RMHMC

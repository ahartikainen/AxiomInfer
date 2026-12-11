import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledCappedLawDefinitions
import AxIProofs.CoupledCappedRunDefinitions
import AxIProofs.CoupledGuardedTransitionSound
import AxIProofs.CoupledGeneratedMomentumPair

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability

theorem coupled_capped_position_box_sound {d k : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (ha : 0 < c.alpha)
    (b : StableBranch (coupledDenseForce e (c.alpha : ℝ)) (coupledDenseVelocity e (c.alpha : ℝ)) (eps : ℝ))
    (plan : FixedBranchPlan d) (hk : b.kickRegion = rootDomain plan.kick.domain)
    (hd : b.driftRegion = rootDomain plan.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (q out : BoxVec d) (x : Vec d) (hq : boxContains q x)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → Fin k → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (hdraws : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (List.ofFn (rs i)))
    (u : RatInterval) (ur : ℝ) (hu : Contains u.real (Real.log ur))
    (ho : coupledCappedPositionBox c e eps n plan O q bs u = some out) :
    boxContains out (coupledCappedPosition e (c.alpha : ℝ) (eps : ℝ) b n x (rawPairs rs,ur)) := by
  classical
  cases hg : coupledMomentumRefreshBox c.bits c.terms c.parts c.fuel c.alpha e q c.rotations bs with
  | none => simp [coupledCappedPositionBox,hg] at ho
  | some res =>
    have he := coupled_momentum_refresh_box_sound c.bits c.terms c.parts c.fuel c.alpha ha e q x hq c.rotations bs _ hdraws res hg
    rw [coupled_generated_momentum_pair e (c.alpha : ℝ) x rs hr] at he
    by_cases h : rawPairs rs ∈ allGaussianSuccess d k
    · rw [ite_eq_left h] at he
      cases he with
      | some hp =>
        rename_i mom
        cases ht : coupledGuardedTransitionBox c e eps n plan O (q,mom) u with
        | none => simp [coupledCappedPositionBox,hg,ht] at ho
        | some a =>
          have hEq : a.1 = out := by simpa [coupledCappedPositionBox,hg,ht] using ho
          have hs := coupled_guarded_transition_sound c e eps n ha b plan hk hd O hO
            (q,mom) a (x,coupledPairMomentum e (c.alpha : ℝ) x (rawPairs rs)) u (Real.log ur) ⟨hq,hp⟩ hu ht
          rw [← hEq,coupledCappedPosition,ite_eq_left h]
          exact hs.1
    · rw [ite_eq_right h] at he
      cases he
      have hEq : q = out := by simpa [coupledCappedPositionBox,hg] using ho
      rw [← hEq,coupledCappedPosition,ite_eq_right h]
      exact hq

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.CoupledLocalStep
import AxiomInfer.MCMC.RMHMC.TransitionResolution
import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledGuardedProposalSound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

/-- A successful complete numerical transition encloses the same fixed
model-derived guarded MH phase as the exact reference. -/
theorem coupled_guarded_transition_sound {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (ha : 0 < c.alpha)
    (b : StableBranch (coupledDenseForce e (c.alpha : ℝ)) (coupledDenseVelocity e (c.alpha : ℝ)) (eps : ℝ))
    (plan : FixedBranchPlan d) (hk : b.kickRegion = rootDomain plan.kick.domain)
    (hd : b.driftRegion = rootDomain plan.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (u : RatInterval) (r : ℝ)
    (hz : phaseContains a z) (hu : Contains u.real r)
    (ho : coupledGuardedTransitionBox c e eps n plan O a u = some out) :
    phaseContains out (guardedReference b n (fun v => coupledDenseEnergy e (c.alpha : ℝ) v.1 v.2) z r) := by
  cases hp : coupledGuardedProposalBox c e eps n plan O a with
  | none => simp [coupledGuardedTransitionBox,partialGuardedFinish,hp] at ho
  | some probe =>
    have hs := coupled_guarded_proposal_sound c e eps n ha b plan hk hd O hO a z hz probe hp
    cases probe with
    | none =>
      have he : a = out := by simpa [coupledGuardedTransitionBox,partialGuardedFinish,hp] using ho
      subst out
      unfold guardedReference
      rw [guarded_proposal_not_mem _ _ hs]
      simpa using hz
    | some candidate =>
      obtain ⟨hg,hc⟩ := hs
      unfold guardedReference
      rw [guarded_proposal_mem _ _ hg]
      exact partial_guarded_finish_sound (coupledConfigEnergy c e)
        (fun v => coupledDenseEnergy e (c.alpha : ℝ) v.1 v.2)
        (fun aa zz oo hzz hoo => coupled_config_energy_sound c e ha aa zz hzz oo hoo) a candidate out z (stableProposal b n z) u r hz hc hu
        (by simpa [coupledGuardedTransitionBox,hp] using ho)

end AxiomInfer.RMHMC

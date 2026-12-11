import AxiomInfer.MCMC.RMHMC.CoupledLocalStep
import AxiomInfer.MCMC.RMHMC.TransitionResolution
import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledForceEven
import AxIProofs.CoupledVelocityOdd

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

theorem coupled_guarded_proposal_sound {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (ha : 0 < c.alpha)
    (b : StableBranch (coupledDenseForce e (c.alpha : ℝ)) (coupledDenseVelocity e (c.alpha : ℝ)) (eps : ℝ))
    (plan : FixedBranchPlan d) (hk : b.kickRegion = rootDomain plan.kick.domain)
    (hd : b.driftRegion = rootDomain plan.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (hz : phaseContains a z)
    (out : Option (Phase (BoxVec d))) (ho : coupledGuardedProposalBox c e eps n plan O a = some out) :
    match out with
    | none => z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n)
    | some candidate => z ∈ roundTripDomain (stableProposal b n) (stableRunDomain b n) ∧
        phaseContains candidate (stableProposal b n z) := by
  have hs := guarded_proposal_box_sound c.bits n eps _ _ b _ _ _ _
    (coupled_config_force_oracle c e ha) (coupled_config_velocity_oracle c e ha)
    plan hk hd O hO (coupled_force_even e _) (coupled_velocity_odd e _) a z hz out ho
  cases out <;> exact hs

end AxiomInfer.RMHMC

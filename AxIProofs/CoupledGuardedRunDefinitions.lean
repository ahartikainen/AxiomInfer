import AxiomInfer.MCMC.RMHMC.CoupledLocalStep
import AxiomInfer.MCMC.RMHMC.TransitionResolution
import AxiomInfer.MCMC.RMHMC.PartialGuardFinish

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

/-- The original model supplies the force, velocity, both implicit
Jacobians and the partial energy oracle. Only a fixed branch plan and
its domain classifier are supplied by the caller. -/
def coupledGuardedProposalBox {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (plan : FixedBranchPlan d)
    (O : Phase (BoxVec d) → Option Bool) (a : Phase (BoxVec d)) :
    Option (Option (Phase (BoxVec d))) :=
  guardedProposalBox c.bits n eps (coupledConfigForce c e) (coupledConfigVelocity c e)
    (coupledKickJacobianBox c e eps) (coupledDriftJacobianBox c e eps) plan O a

def coupledGuardedTransitionBox {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (plan : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool)
    (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  partialGuardedFinish (coupledConfigEnergy c e) a u (coupledGuardedProposalBox c e eps n plan O a)

theorem coupled_guarded_unresolved_probe {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (plan : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool)
    (a : Phase (BoxVec d)) (u : RatInterval)
    (h : coupledGuardedProposalBox c e eps n plan O a = none) :
    coupledGuardedTransitionBox c e eps n plan O a u = none := by
  simp [coupledGuardedTransitionBox,partialGuardedFinish,h]

end AxiomInfer.RMHMC

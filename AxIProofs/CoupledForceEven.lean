import AxiomInfer.MCMC.RMHMC.CoupledLocalStep
import AxiomInfer.MCMC.RMHMC.TransitionResolution
import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxIProofs.CoupledGuardedRunDefinitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

theorem coupled_force_even {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q r : Vec d) :
    coupledDenseForce e alpha q (-r) = coupledDenseForce e alpha q r := by
  exact dense_force_even _ _ _ _

end AxiomInfer.RMHMC

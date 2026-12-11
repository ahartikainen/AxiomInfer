import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

theorem partial_finish_unknown_probe {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (a : Phase (BoxVec d)) (u : RatInterval) : partialGuardedFinish E a u none = none := by
  rfl

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

theorem partial_finish_total_agrees {d : Nat} (E : Phase (BoxVec d) → RatInterval)
    (a : Phase (BoxVec d)) (u : RatInterval) (probe : Option (Option (Phase (BoxVec d)))) :
    partialGuardedFinish (fun z => some (E z)) a u probe = ratGuardedFinish E a u probe := by
  cases probe with
  | none => rfl
  | some v => cases v with
    | none => rfl
    | some b => cases h : ratLogDecision u (E a) (E b) <;> simp [partialGuardedFinish,ratGuardedFinish,h]

end AxiomInfer.RMHMC

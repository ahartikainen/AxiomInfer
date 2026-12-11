import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

theorem partial_finish_admitted_none_iff {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (a b : Phase (BoxVec d)) (u : RatInterval) :
    partialGuardedFinish E a u (some (some b)) = none ↔
      E a = none ∨ E b = none ∨ ∃ ea eb, E a = some ea ∧ E b = some eb ∧ ratLogDecision u ea eb = .ambiguous := by
  cases ha : E a with
  | none => simp [partialGuardedFinish,ha]
  | some ea => cases hb : E b with
    | none => simp [partialGuardedFinish,ha,hb]
    | some eb => cases hd : ratLogDecision u ea eb <;> simp [partialGuardedFinish,ha,hb,hd]

end AxiomInfer.RMHMC

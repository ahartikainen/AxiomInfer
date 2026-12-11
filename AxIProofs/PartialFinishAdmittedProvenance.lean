import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

theorem partial_finish_admitted_provenance {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (a b out : Phase (BoxVec d)) (u : RatInterval)
    (h : partialGuardedFinish E a u (some (some b)) = some out) :
    ∃ ea eb, E a = some ea ∧ E b = some eb ∧
      ((ratLogDecision u ea eb = .accept ∧ out = b) ∨ (ratLogDecision u ea eb = .reject ∧ out = a)) := by
  cases ha : E a with
  | none => simp [partialGuardedFinish,ha] at h
  | some ea =>
    cases hb : E b with
    | none => simp [partialGuardedFinish,ha,hb] at h
    | some eb =>
      cases hd : ratLogDecision u ea eb with
      | accept => exact ⟨ea,eb,rfl,rfl,Or.inl ⟨hd,(by simpa [partialGuardedFinish,ha,hb,hd] using h.symm)⟩⟩
      | reject => exact ⟨ea,eb,rfl,rfl,Or.inr ⟨hd,(by simpa [partialGuardedFinish,ha,hb,hd] using h.symm)⟩⟩
      | ambiguous => simp [partialGuardedFinish,ha,hb,hd] at h

end AxiomInfer.RMHMC

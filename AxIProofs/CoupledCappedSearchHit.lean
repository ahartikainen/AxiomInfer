import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledCappedLawDefinitions
import AxIProofs.CoupledCappedRunDefinitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability

theorem coupled_capped_search_hit {d : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat)
    (attempt : Nat → CoupledCappedAttempt d) (ps : List Nat) (p : Nat) (out : BoxVec d)
    (h : coupledCappedSearch alpha e eps n attempt ps = some (p,out)) :
    p ∈ ps ∧ (attempt p).run alpha e eps n = some out := by
  induction ps with
  | nil => simp [coupledCappedSearch] at h
  | cons j js ih =>
    cases he : (attempt j).run alpha e eps n with
    | none =>
      obtain ⟨hm,hv⟩ := ih (by simpa [coupledCappedSearch,List.findSome?,he] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩
    | some v =>
      have hh : j = p ∧ v = out := by simpa [coupledCappedSearch,List.findSome?,he] using h
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨List.mem_cons_self,he⟩

end AxiomInfer.RMHMC

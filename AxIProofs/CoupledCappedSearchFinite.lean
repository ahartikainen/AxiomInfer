import AxIProofs.CoupledCappedRunDefinitions
import AxIProofs.CoupledCappedSearchNone
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

theorem coupled_capped_search_finite {d : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat)
    (attempt : Nat → CoupledCappedAttempt d)
    (h : ∃ k, ((attempt k).run alpha e eps n).isSome = true) :
    ∃ k p out, coupledCappedSearch alpha e eps n attempt (List.range (k+1)) = some (p,out) := by
  obtain ⟨k,hk⟩ := h
  cases he : coupledCappedSearch alpha e eps n attempt (List.range (k+1)) with
  | none =>
    have hn := (coupled_capped_search_none alpha e eps n attempt _).mp he k (List.mem_range.mpr (Nat.lt_succ_self k))
    simp [hn] at hk
  | some po => exact ⟨k,po.1,po.2,he⟩

end AxiomInfer.RMHMC

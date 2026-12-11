import AxIProofs.CoupledCappedRunDefinitions
import AxIProofs.CoupledCappedSearchFinite
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

theorem coupled_capped_search_eventually {d : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat)
    (attempt : Nat → CoupledCappedAttempt d)
    (h : ∀ᶠ k in atTop, ((attempt k).run alpha e eps n).isSome = true) :
    ∃ k p out, coupledCappedSearch alpha e eps n attempt (List.range (k+1)) = some (p,out) := by
  exact coupled_capped_search_finite alpha e eps n attempt h.exists

end AxiomInfer.RMHMC

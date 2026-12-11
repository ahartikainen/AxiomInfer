import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledCappedLawDefinitions
import AxIProofs.CoupledCappedRunDefinitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability

theorem coupled_capped_search_none {d : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat)
    (attempt : Nat → CoupledCappedAttempt d) (ps : List Nat) :
    coupledCappedSearch alpha e eps n attempt ps = none ↔ ∀ p ∈ ps, (attempt p).run alpha e eps n = none := by
  induction ps with
  | nil => simp [coupledCappedSearch]
  | cons p ps ih =>
    cases he : (attempt p).run alpha e eps n with
    | none => simp [coupledCappedSearch, List.findSome?, he]
    | some value => simp [coupledCappedSearch, List.findSome?, he]

end AxiomInfer.RMHMC

import AxiomInfer.Execution.CertifiedBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_certified_lane_inactive {S R : Type*} {n : Nat} (active : Fin n → Bool) (step : Fin n → S → R → Option S)
    (i : Fin n) (s : S) (r : R) (h : active i = false) : certifiedLane active step i s r = some s := by
  simp [certifiedLane,h]

end AxiomInfer.Execution

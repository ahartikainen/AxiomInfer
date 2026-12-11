import AxiomInfer.Execution.CertifiedBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_validated_batch_inactive_frame {S R : Type*} {n : Nat} (o inv : Fin n → Fin n) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs out : Fin n → S) (random : Fin n → R)
    (h : validatedBatch o inv active step xs random = some out) (i : Fin n) (ha : active i = false) : out i = xs i := by
  have hs := (validated_batch_refines o inv active step xs out random h).2 i
  simpa [certifiedLane,ha,eq_comm] using hs

end AxiomInfer.Execution

import AxiomInfer.Execution.CertifiedBatch
import AxIProofs.BankValidatedBatchOutputIff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_validated_batch_empty {S R : Type*} (o inv : Fin 0 → Fin 0) (active : Fin 0 → Bool)
    (step : Fin 0 → S → R → Option S) (xs : Fin 0 → S) (random : Fin 0 → R) :
    validatedBatch o inv active step xs random = some xs := by
  apply (bank_validated_batch_output_iff _ _ _ _ _ _ _).mpr
  exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

end AxiomInfer.Execution

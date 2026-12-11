import AxiomInfer.Execution.CertifiedBatch
import AxIProofs.BankValidatedBatchOutputIff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_validated_batch_schedule_invariant {S R : Type*} {n : Nat} (o i o' i' : Fin n → Fin n) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs : Fin n → S) (random : Fin n → R)
    (h : ∀ j, o (i j) = j) (h' : ∀ j, o' (i' j) = j) :
    validatedBatch o i active step xs random = validatedBatch o' i' active step xs random := by
  cases h₁ : validatedBatch o i active step xs random with
  | some out =>
    have hs := (bank_validated_batch_output_iff _ _ _ _ _ _ _).mp h₁
    exact ((bank_validated_batch_output_iff _ _ _ _ _ _ _).mpr ⟨h',hs.2⟩).symm
  | none =>
    cases h₂ : validatedBatch o' i' active step xs random with
    | none => rfl
    | some out =>
      have hs := (bank_validated_batch_output_iff _ _ _ _ _ _ _).mp h₂
      have he := (bank_validated_batch_output_iff o i active step xs out random).mpr ⟨h,hs.2⟩
      rw [h₁] at he
      contradiction

end AxiomInfer.Execution

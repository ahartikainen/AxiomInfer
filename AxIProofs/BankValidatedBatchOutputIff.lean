import AxiomInfer.Execution.CertifiedBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_validated_batch_output_iff {S R : Type*} {n : Nat} (order inverse : Fin n → Fin n) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs out : Fin n → S) (random : Fin n → R) :
    validatedBatch order inverse active step xs random = some out ↔
    (∀ i, order (inverse i) = i) ∧ (∀ i, certifiedLane active step i (xs i) (random i) = some (out i)) := by
  constructor
  · exact validated_batch_refines order inverse active step xs out random
  · rintro ⟨he,hs⟩
    have ht : ∀ i, (certifiedLane active step i (xs i) (random i)).isSome := by intro i; simp [hs i]
    obtain ⟨out', ho⟩ := certified_batch_total order inverse he active step xs random ht
    have eq : out' = out := by
      funext i
      exact Option.some.inj ((certified_batch_refines order inverse he active step xs out' random ho i).symm.trans (hs i))
    simpa [validatedBatch, he, eq] using ho

end AxiomInfer.Execution

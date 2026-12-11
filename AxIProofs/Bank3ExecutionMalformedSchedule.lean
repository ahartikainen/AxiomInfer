import AxiomInfer.Execution.CertifiedBatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_execution_malformed_schedule {S R : Type*} {n : Nat} (order inverse : Fin n → Fin n) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs : Fin n → S) (random : Fin n → R)
    (h : ∃ i, order (inverse i) ≠ i) : AxiomInfer.Execution.validatedBatch order inverse active step xs random = none := by
  have hh : ¬ ∀ i, order (inverse i) = i := by
    rintro hall
    obtain ⟨i,hi⟩ := h
    exact hi (hall i)
  simp [AxiomInfer.Execution.validatedBatch,hh]

end AxiomInfer.Bank3

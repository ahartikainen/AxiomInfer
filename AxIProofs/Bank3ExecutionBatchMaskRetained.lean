import AxiomInfer.Execution.CertifiedBatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_execution_batch_mask_retained {S R : Type*} {n : Nat} (order inverse : Fin n → Fin n) (ho : ∀ i, order (inverse i) = i)
    (active : Fin n → Bool) (step : Fin n → S → R → Option S) (xs out : Fin n → S) (random : Fin n → R)
    (h : AxiomInfer.Execution.certifiedBatch order inverse active step xs random = some out) (i : Fin n) (hi : active i = false) : out i = xs i := by
  have hh := AxiomInfer.Execution.certified_batch_refines order inverse ho active step xs out random h i
  simpa [AxiomInfer.Execution.certifiedLane,hi] using hh.symm

end AxiomInfer.Bank3

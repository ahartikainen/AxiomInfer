import AxiomInfer.Execution.CertifiedBatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_execution_empty_batch {S R : Type*} (order inverse : Fin 0 → Fin 0) (active : Fin 0 → Bool)
    (step : Fin 0 → S → R → Option S) (xs : Fin 0 → S) (random : Fin 0 → R) :
    AxiomInfer.Execution.certifiedBatch order inverse active step xs random = some xs := by
  obtain ⟨out,h⟩ := AxiomInfer.Execution.certified_batch_total order inverse (fun i => Fin.elim0 i) active step xs random (fun i => Fin.elim0 i)
  have he : out = xs := funext (fun i => Fin.elim0 i)
  exact he ▸ h

end AxiomInfer.Bank3

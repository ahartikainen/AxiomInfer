import AxiomInfer.Execution.FiniteBatch
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_schedule_masked_zero_work {S R : Type*} {n : Nat} (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) : gatherArray order (maskedStep (fun _ => false) step) xs random = xs := by
  funext i
  exact masked_array_inactive order (fun _ => false) step xs random i rfl

end AxiomInfer.Execution

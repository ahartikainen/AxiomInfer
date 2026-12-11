import AxiomInfer.Execution.Schedule
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_schedule_owner_surjective {n : Nat} (order inverse : Fin n → Fin n) (h : ∀ i, order (inverse i) = i) : Function.Surjective order := by
  intro i
  exact ⟨inverse i,h i⟩

end AxiomInfer.Execution

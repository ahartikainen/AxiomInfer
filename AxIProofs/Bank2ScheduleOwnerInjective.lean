import AxiomInfer.Execution.Schedule
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_schedule_owner_injective {n : Nat} (order inverse : Fin n → Fin n) (h : ∀ i, order (inverse i) = i) : Function.Injective inverse := by
  intro i j hij
  rw [← h i, ← h j, hij]

end AxiomInfer.Execution

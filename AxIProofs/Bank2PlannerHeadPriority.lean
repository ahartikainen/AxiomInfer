import AxiomInfer.Execution.Tape
import AxIProofs.Bank2PlannerOnlyAdmitted
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_planner_head_priority (admissible : Backend → Bool) (b : Backend) (rest : List Backend) (h : admissible b = true) : bank2SelectBackend admissible (b::rest) = some b := by
  simp [bank2SelectBackend,h]

end AxiomInfer.Execution

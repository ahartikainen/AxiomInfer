import AxiomInfer.Execution.Tape
import AxIProofs.Bank2PlannerOnlyAdmitted
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_planner_none_iff (admissible : Backend → Bool) (choices : List Backend) : bank2SelectBackend admissible choices = none ↔ ∀ b ∈ choices, admissible b = false := by
  induction choices with
  | nil => simp [bank2SelectBackend]
  | cons b bs ih =>
    by_cases hb : admissible b = true
    · simp [bank2SelectBackend,hb]
    · have hf : admissible b = false := Bool.eq_false_of_not_eq_true hb
      simp [bank2SelectBackend,hf,ih]

end AxiomInfer.Execution

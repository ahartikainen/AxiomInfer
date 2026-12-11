import AxiomInfer.Execution.Schedule
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_schedule_checkpoint_append {S T : Type*} {n : Nat} (step : Fin n → S → T → S) (random : Nat → Fin n → T)
    (a b : Nat) (xs : Fin n → S) :
    serialRounds step random (a+b) xs = serialRounds step (fun t => random (a+t)) b (serialRounds step random a xs) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, serialRounds, serialRounds, ih]

end AxiomInfer.Execution

import AxiomInfer.Execution.FiniteBatch
import AxIProofs.Bank2AdapterPayloadShapeSuccess
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_adapter_wrong_output_shape (t : NumericalTape (Array ℚ)) (key : TapeKey) (input : Array ℚ) (d : Nat) (h : t.payload.size ≠ d) : bank2ReadGradient t key input d = none := by
  unfold bank2ReadGradient
  by_cases hd : input.size = d
  · simp only [ite_eq_left hd]
    unfold lookupTape
    split <;> simp [h]
  · simp [hd]

end AxiomInfer.Execution

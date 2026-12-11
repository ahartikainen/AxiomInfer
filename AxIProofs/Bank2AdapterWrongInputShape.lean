import AxiomInfer.Execution.FiniteBatch
import AxIProofs.Bank2AdapterPayloadShapeSuccess
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_adapter_wrong_input_shape (t : NumericalTape (Array ℚ)) (key : TapeKey) (input : Array ℚ) (d : Nat) (h : input.size ≠ d) : bank2ReadGradient t key input d = none := by
  simp [bank2ReadGradient,h]

end AxiomInfer.Execution

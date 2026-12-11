import AxiomInfer.Core.Model
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer



theorem bank2_validation_zero_vector_direction {d : Nat} (model : Model d) (q g : Vec d) (h : GradientAt model q g) : (fderiv ℝ model.logDensity q) (fun _ => 0) = 0 := by
  rw [h.2]
  simp

end AxiomInfer

import AxiomInfer.Core.Model
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer



theorem bank2_validation_empty_model_gradient (model : Model 0) (q g v : Vec 0) (h : GradientAt model q g) : (fderiv ℝ model.logDensity q) v = 0 := by
  rw [h.2]
  simp

end AxiomInfer

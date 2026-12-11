import AxiomInfer.Core.Model
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer



theorem bank2_provider_gradient_transport {d : Nat} (model : Model d) (primal : Vec d → ℝ) (gradient : Vec d → Vec d)
    (hbind : primal = model.logDensity)
    (hprovider : ∀ q, DifferentiableAt ℝ primal q ∧ ∀ v : Vec d, (fderiv ℝ primal q) v = ∑ i, gradient q i * v i) :
    ∀ q, GradientAt model q (gradient q) := by
  intro q
  unfold GradientAt
  rw [← hbind]
  exact hprovider q

end AxiomInfer

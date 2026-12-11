import AxiomInfer.Core.Model
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer



theorem bank2_provider_hvp_transport {d : Nat} (gradient providerGradient : Vec d → Vec d) (q v hv : Vec d)
    (hbind : providerGradient = gradient)
    (hp : DifferentiableAt ℝ providerGradient q ∧ (fderiv ℝ providerGradient q) v = hv) :
    HessianVectorAt gradient q v hv := by
  unfold HessianVectorAt
  rw [← hbind]
  exact hp

end AxiomInfer

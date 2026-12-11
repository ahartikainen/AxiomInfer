import AxiomInfer.Variational.ELBO
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank2_vi_affine_shift_equivariance {d : Nat} (mu sigma eps shift : Fin d → ℝ) :
    reparameterize (fun i => mu i+shift i) sigma eps = fun i => reparameterize mu sigma eps i+shift i := by
  funext i
  unfold reparameterize
  ring

end AxiomInfer.Variational

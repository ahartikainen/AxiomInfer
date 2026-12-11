import AxIProofs.AadBank2InverseResidual
import Mathlib.Basic.Real.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.RMHMC



theorem bank2_rmhmc_implicit_residual_error (f : ℝ → ℝ) (root approx target m residual : ℝ) (hm : 0 < m)
    (hsep : m*|approx-root| ≤ |f approx-f root|) (hroot : f root = target) (hres : |f approx-target| ≤ residual) :
    |approx-root| ≤ residual/m := by
  exact AxiomADBatch.L4Bank2.inverse_residual f approx root target m residual hm hsep hroot hres

end AxiomInfer.RMHMC

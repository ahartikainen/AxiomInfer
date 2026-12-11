import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank2_vi_gradient_update_error (theta thetaHat grad gradHat step et eg : ℝ) (ht : |thetaHat-theta| ≤ et) (hg : |gradHat-grad| ≤ eg) :
    |(thetaHat+step*gradHat)-(theta+step*grad)| ≤ et+|step| * eg := by
  rw [show thetaHat+step*gradHat-(theta+step*grad)=(thetaHat-theta)+step*(gradHat-grad) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add ht (mul_le_mul_of_nonneg_left hg (abs_nonneg _))

end AxiomInfer.Variational

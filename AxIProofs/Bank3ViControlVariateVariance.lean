import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_vi_control_variate_variance (vg vh cov : ℝ) (hh : 0 < vh) : vg-2*(cov/vh)*cov+(cov/vh)^2*vh = vg-cov^2/vh ∧ vg-cov^2/vh ≤ vg := by
  constructor
  · field_simp [ne_of_gt hh]; ring
  · linarith [div_nonneg (sq_nonneg cov) hh.le]

end AxiomInfer.Bank3

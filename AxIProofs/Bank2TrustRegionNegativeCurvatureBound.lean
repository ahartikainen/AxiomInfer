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
namespace AxiomInfer.Optimization



theorem bank2_trust_region_negative_curvature_bound (g curvature radius norm : ℝ) (hg : g ≤ 0) (hc : curvature < 0) (hr : 0 < radius) (hn : 0 < norm) :
    0 < -(radius/norm)*g-(radius/norm)^2*curvature/2 := by
  have ht : 0 < radius/norm := div_pos hr hn
  have h1 : (radius/norm)*g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hg
  have h2 : (radius/norm)^2*curvature < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht.ne') hc
  linarith

end AxiomInfer.Optimization

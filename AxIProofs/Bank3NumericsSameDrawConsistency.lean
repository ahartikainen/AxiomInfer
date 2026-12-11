import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Numerics.Precision
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_numerics_same_draw_consistency (a b a' b' : AxiomInfer.Numerics.Enclosure) (x y : ℝ)
    (hx : AxiomInfer.Numerics.Contains a x) (hy : AxiomInfer.Numerics.Contains b y)
    (hx' : AxiomInfer.Numerics.Contains a' x) (hy' : AxiomInfer.Numerics.Contains b' y)
    (ha : AxiomInfer.Numerics.compare a b = .accept) : AxiomInfer.Numerics.compare a' b' ≠ .reject := by
  intro hr
  exact (not_lt_of_ge (AxiomInfer.Numerics.accept_sound hx hy ha)) (AxiomInfer.Numerics.reject_sound hx' hy' hr)

end AxiomInfer.Bank3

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



theorem bank3_numerics_compare_accept_tighten (a b a' b' : AxiomInfer.Numerics.Enclosure) (ha : a'.hi ≤ a.hi) (hb : b.lo ≤ b'.lo)
    (h : AxiomInfer.Numerics.compare a b = .accept) : AxiomInfer.Numerics.compare a' b' = .accept := by
  have hh : a.hi ≤ b.lo := by
    unfold AxiomInfer.Numerics.compare at h
    split at h
    next hx => exact hx
    next => split at h <;> contradiction
  unfold AxiomInfer.Numerics.compare
  simp [ha.trans (hh.trans hb)]

end AxiomInfer.Bank3

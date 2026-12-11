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



theorem bank3_numerics_compare_reject_tighten (a b a' b' : AxiomInfer.Numerics.Enclosure) (ha : a.lo ≤ a'.lo) (hb : b'.hi ≤ b.hi)
    (h : AxiomInfer.Numerics.compare a b = .reject) : AxiomInfer.Numerics.compare a' b' = .reject := by
  have hh : b.hi < a.lo := by
    unfold AxiomInfer.Numerics.compare at h
    split at h
    next => contradiction
    next => split at h <;> simp_all
  have ht : b'.hi < a'.lo := lt_of_le_of_lt hb (lt_of_lt_of_le hh ha)
  have hno : ¬ a'.hi ≤ b'.lo := by
    intro hc
    exact (not_lt_of_ge (a'.ordered.trans (hc.trans b'.ordered))) ht
  unfold AxiomInfer.Numerics.compare
  simp [hno,ht]

end AxiomInfer.Bank3

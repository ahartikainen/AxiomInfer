import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.NUTS

/-- Ideal multinomial mass of a merged tree, prior to finite-precision
log-sum-exp implementation. Zero-mass groups are never sampled. -/
def treeCapacity (depth : Nat) : Nat := 2 ^ depth

theorem capacity_doubles (depth : Nat) : treeCapacity (depth+1) = 2 * treeCapacity depth := by
  simp [treeCapacity, pow_succ, Nat.mul_comm]

theorem capacity_positive (depth : Nat) : 0 < treeCapacity depth := by
  unfold treeCapacity
  positivity

theorem merge_left_probability {left right item : ℝ}
    (hl : 0 < left) (hr : 0 ≤ right) :
    (left / (left+right)) * (item / left) = item / (left+right) := by
  have ht : left + right ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hl, ht]
  <;> ring

theorem merge_right_probability {left right item : ℝ}
    (hl : 0 ≤ left) (hr : 0 < right) :
    (right / (left+right)) * (item / right) = item / (left+right) := by
  have ht : left + right ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hr, ht]
  <;> ring

theorem merge_probabilities_sum_one {left right : ℝ}
    (h : left+right ≠ 0) : left/(left+right) + right/(left+right) = 1 := by
  rw [← add_div, div_self h]

/-- A zero-mass subtree contributes no selection probability when the other
subtree has positive mass. -/
theorem zero_left_probability {right : ℝ} (h : 0 < right) :
    (0 : ℝ)/(0+right) = 0 ∧ right/(0+right) = 1 := by
  simp [ne_of_gt h]

end AxiomInfer.NUTS

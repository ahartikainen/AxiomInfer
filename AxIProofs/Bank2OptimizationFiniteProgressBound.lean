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



theorem bank2_optimization_finite_progress_bound (f : Nat → ℝ) (lower delta : ℝ) (hl : ∀ k, lower ≤ f k)
    (h : ∀ k, f (k+1) ≤ f k-delta) (n : Nat) : (n:ℝ)*delta ≤ f 0-lower := by
  have hb : ∀ k : Nat, f k ≤ f 0-(k:ℝ)*delta := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [h k, ih]
  linarith [hl n, hb n]

end AxiomInfer.Optimization

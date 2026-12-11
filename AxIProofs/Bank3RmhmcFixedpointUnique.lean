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



theorem bank3_rmhmc_fixedpoint_unique (f : ℝ → ℝ) (x y ρ : ℝ) (hr : ρ < 1) (hx : f x = x) (hy : f y = y)
    (h : |f x-f y| ≤ ρ*|x-y|) : x = y := by
  rw [hx,hy] at h
  by_contra hn
  have hp : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hh := mul_pos (sub_pos.mpr hr) hp
  nlinarith

end AxiomInfer.Bank3

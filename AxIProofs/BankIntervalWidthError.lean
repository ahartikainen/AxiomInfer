import AxiomInfer.Numerics.RationalInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_interval_width_error (a : RatInterval) (x y : ℝ) (hx : Contains a.real x) (hy : Contains a.real y) :
    |x - y| ≤ (a.hi : ℝ) - (a.lo : ℝ) := by
  change (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ) at hx
  change (a.lo : ℝ) ≤ y ∧ y ≤ (a.hi : ℝ) at hy
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end AxiomInfer.Numerics

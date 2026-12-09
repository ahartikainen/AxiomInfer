import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Optimization

/-- Armijo sufficient decrease for minimization. A line search algorithm
must separately establish its premise and termination/failure policy. -/
theorem armijo_strict_descent {old new step c slope : ℝ}
    (hs : 0 < step) (hc : 0 < c) (hd : slope < 0)
    (armijo : new ≤ old + c * step * slope) : new < old := by
  have hneg : c * step * slope < 0 := mul_neg_of_pos_of_neg (mul_pos hc hs) hd
  linarith

/-- Given the smoothness upper bound along a negative gradient step,
prove strict descent with an admissible step size and nonzero gradient. -/
theorem gradient_step_descent {old new step lipschitz normSq : ℝ}
    (hs : 0 < step) (hn : 0 < normSq) (hl : lipschitz * step < 2)
    (bound : new ≤ old - step * normSq + lipschitz * step^2 * normSq / 2) :
    new < old := by
  have hp : 0 < step * normSq := mul_pos hs hn
  have hm : 0 < 1 - lipschitz * step / 2 := by linarith
  have hd : 0 < (step * normSq) * (1 - lipschitz * step / 2) := mul_pos hp hm
  calc
    new ≤ old - step * normSq + lipschitz * step^2 * normSq / 2 := bound
    _ = old - (step * normSq) * (1 - lipschitz * step / 2) := by ring
    _ < old := by linarith

/-- Algebra behind the inverse BFGS positive quadratic form. The matrix
update and positive-curvature proof remain separate obligations. -/
theorem bfgs_quadratic_nonneg {base sy projection : ℝ}
    (hb : 0 ≤ base) (hs : 0 < sy) : 0 ≤ base + projection^2 / sy :=
  add_nonneg hb (div_nonneg (sq_nonneg _) (le_of_lt hs))

end AxiomInfer.Optimization

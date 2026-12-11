import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! 152-rounded-contraction-error: error-mul. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open scoped BigOperators

theorem error_mul (a b x y ea eb : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) :
  |a*b-x*y| ≤ |a| * eb+|y| * ea := by
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  calc
    _ ≤ |a*(b-y)|+|(a-x)*y| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      have h : |a-x| * |y| ≤ ea * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (by simpa only [mul_comm ea |y|] using h)

end AxiomADBatch.L4Wave1

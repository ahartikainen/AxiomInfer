import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Stable two-term log-sum-exp after common shift; supporting proof, not native L4 certification. -/
namespace AxiomADBatch.L4Bank2
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators


theorem logsumexp_two_shift (x y m : ℝ) : Real.log (Real.exp x+Real.exp y) = m+Real.log (Real.exp (x-m)+Real.exp (y-m)) := by
  have h : Real.exp m*(Real.exp (x-m)+Real.exp (y-m))=Real.exp x+Real.exp y := by
    rw [mul_add,← Real.exp_add,← Real.exp_add]
    rw [show m+(x-m)=x by ring,show m+(y-m)=y by ring]
  rw [← h,Real.log_mul (by positivity) (by positivity),Real.log_exp]

end AxiomADBatch.L4Bank2

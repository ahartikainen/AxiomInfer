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

/-! Compose provider, input and final-rounding budgets; supporting proof, not native L4 certification. -/
namespace AxiomADBatch.L4Bank2
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators


theorem local_lipschitz_compose (v r exactValue y input approxInput eIn L eProvider eRound : ℝ) (hL : 0 ≤ L) (hi : |approxInput-input| ≤ eIn) (hp : |r-exactValue| ≤ eProvider) (hf : |exactValue-y| ≤ L*|approxInput-input|) (hround : |r-v| ≤ eRound) : |v-y| ≤ eRound+eProvider+L*eIn := by
  have h1 : |v-r| ≤ eRound := by simpa [abs_sub_comm] using hround
  have h2 : |r-y| ≤ eProvider+L*eIn := calc
    _ = |(r-exactValue)+(exactValue-y)| := by congr 1 <;> ring
    _ ≤ |r-exactValue|+|exactValue-y| := abs_add_le _ _
    _ ≤ _ := add_le_add hp (hf.trans (mul_le_mul_of_nonneg_left hi hL))
  calc
    _ = |(v-r)+(r-y)| := by congr 1 <;> ring
    _ ≤ |v-r|+|r-y| := abs_add_le _ _
    _ ≤ _ := by linarith

end AxiomADBatch.L4Bank2

import AxiomInfer.Optimization.NumericalSearch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank_armijo_search_none_iff (old slope : AxiomInfer.Numerics.RatInterval) (c : ℚ) (eval : ℚ → AxiomInfer.Numerics.RatInterval) (ss : List ℚ) :
    searchArmijo old slope c eval ss = none ↔ ∀ t ∈ ss, certifiedArmijo old (eval t) slope c t = false := by
  induction ss with
  | nil => simp [searchArmijo]
  | cons a as ih => cases h : certifiedArmijo old (eval a) slope c a <;> simp [searchArmijo,h,ih]

end AxiomInfer.Optimization

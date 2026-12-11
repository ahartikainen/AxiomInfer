import AxiomInfer.Optimization.NumericalSearch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank_armijo_search_append (old slope : AxiomInfer.Numerics.RatInterval) (c : ℚ) (eval : ℚ → AxiomInfer.Numerics.RatInterval) (as bs : List ℚ) :
    searchArmijo old slope c eval (as++bs) = (searchArmijo old slope c eval as).orElse (fun _ => searchArmijo old slope c eval bs) := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : certifiedArmijo old (eval a) slope c a <;> simp [searchArmijo,h,ih]

end AxiomInfer.Optimization

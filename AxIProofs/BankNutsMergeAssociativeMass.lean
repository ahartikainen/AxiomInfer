import AxiomInfer.MCMC.NUTS.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank_nuts_merge_associative_mass (a b c item : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((a+b)/(a+b+c)) * ((a/(a+b)) * (item/a)) = item/(a+b+c) := by
  rw [merge_left_probability ha hb, merge_left_probability (by linarith : 0 < a+b) hc]

end AxiomInfer.NUTS

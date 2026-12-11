import AxiomInfer.Execution.Random
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_draw_range_disjoint (r c t p start n i j : Nat) (hi : i < n) :
    address r c t p (start+i) ≠ address r c t p (start+n+j) := by
  apply different_draws_distinct
  omega

end AxiomInfer.Execution

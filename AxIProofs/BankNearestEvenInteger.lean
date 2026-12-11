import AxiomInfer.Numerics.GlobalBinaryRound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_nearest_even_integer (k : Int) : nearestEven (k : ℚ) = k := by
  have h := nearest_even_optimal (k : ℚ) k
  simp only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact_mod_cast h

end AxiomInfer.Numerics

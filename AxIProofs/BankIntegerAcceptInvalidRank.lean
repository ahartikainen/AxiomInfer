import AxiomInfer.MCMC.IntegerMetropolis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank_integer_accept_invalid_rank (a b r : Nat) : integerAccept a b r = none ↔ acceptCapacity a ≤ r := by
  unfold integerAccept
  split <;> simp_all [not_lt]

end AxiomInfer.Finite

import AxiomInfer.Execution.BoundedRandom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_bounded_rank_zero (capacity word : Nat) : boundedRank capacity 0 word = none := by
  simp [boundedRank]

end AxiomInfer.Execution

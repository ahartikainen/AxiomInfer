import AxiomInfer.Execution.BoundedRandom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_pack_pair_failure_iff (radix high low : Nat) : packPair radix high low = none ↔ radix ≤ low ∨ 2^64 ≤ high*radix+low := by
  unfold packPair
  by_cases hl : low < radix
  · simp [hl]
  · simp [hl]
    omega

end AxiomInfer.Execution

import AxiomInfer.Execution.CertifiedBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_tape_cache_miss_complete {T : Type*} (slot : Option (NumericalTape T)) (key : TapeKey) (input : Array ℚ) :
    cacheRead slot key input = none ↔ ∀ t, slot = some t → t.key ≠ key ∨ t.input ≠ input := by
  cases slot with
  | none => simp [cacheRead]
  | some t =>
    by_cases hk : t.key = key <;> simp [cacheRead, lookupTape, hk]

end AxiomInfer.Execution

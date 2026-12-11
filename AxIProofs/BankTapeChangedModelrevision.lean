import AxiomInfer.Execution.FiniteBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_tape_changed_modelrevision {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ)
      (h : t.key.modelRevision ≠ key.modelRevision) : lookupTape t key input = none := by
  have hk : t.key ≠ key := fun he => h (congrArg TapeKey.modelRevision he)
  simp [lookupTape,hk]

end AxiomInfer.Execution

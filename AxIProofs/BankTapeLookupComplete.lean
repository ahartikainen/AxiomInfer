import AxiomInfer.Execution.FiniteBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_tape_lookup_complete {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ) (v : T) :
    lookupTape t key input = some v ↔ t.key = key ∧ t.input = input ∧ t.payload = v := by
  constructor
  · exact lookup_tape_sound t key input v
  · rintro ⟨hk,hi,hv⟩
    simp [lookupTape,hk,hi,hv]

end AxiomInfer.Execution

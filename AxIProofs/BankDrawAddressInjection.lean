import AxiomInfer.Execution.Random
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_draw_address_injection (r c t p d r' c' t' p' d' : Nat) :
    address r c t p d = address r' c' t' p' d' ↔ r = r' ∧ c = c' ∧ t = t' ∧ p = p' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨congrArg DrawAddress.run h, congrArg DrawAddress.chain h, congrArg DrawAddress.transition h, congrArg DrawAddress.purpose h, congrArg DrawAddress.draw h⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

end AxiomInfer.Execution

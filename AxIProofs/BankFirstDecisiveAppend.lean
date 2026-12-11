import AxiomInfer.Numerics.Escalation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_first_decisive_append (eval : Nat → Decision) (as bs : List Nat) :
    firstDecisive eval (as ++ bs) = (firstDecisive eval as).orElse (fun _ => firstDecisive eval bs) := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : eval a <;> simp [firstDecisive, h, ih]

end AxiomInfer.Numerics

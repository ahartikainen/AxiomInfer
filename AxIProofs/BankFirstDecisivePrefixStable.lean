import AxiomInfer.Numerics.Escalation
import AxIProofs.BankFirstDecisiveAppend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_first_decisive_prefix_stable (eval : Nat → Decision) (as bs : List Nat) (out : Nat × Decision)
    (h : firstDecisive eval as = some out) : firstDecisive eval (as ++ bs) = some out := by
  rw [bank_first_decisive_append, h]
  rfl

end AxiomInfer.Numerics

import AxiomInfer.Numerics.Escalation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_first_decisive_agrees (attempt : AxiomInfer.Execution.DrawAddress → Nat → DecisionInputs)
    (address : AxiomInfer.Execution.DrawAddress) (ps qs : List Nat) (p q : Nat) (u old new : ℝ)
    (hp : ∀ k ∈ ps, AttemptSound attempt address k u old new)
    (hq : ∀ k ∈ qs, AttemptSound attempt address k u old new)
    (ha : decideWithEscalation attempt address ps = some (p, .accept)) :
    decideWithEscalation attempt address qs ≠ some (q, .reject) := by
  intro hb
  exact (not_lt_of_ge (escalation_accept_sound _ _ _ _ _ _ _ hp ha)) (escalation_reject_sound _ _ _ _ _ _ _ hq hb)

end AxiomInfer.Numerics

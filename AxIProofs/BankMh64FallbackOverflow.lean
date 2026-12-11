import AxiomInfer.Numerics.Escalation
import AxIProofs.BankSubtract64FailureIff
import AxIProofs.BankMh64FailureIff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_mh64_fallback_overflow (u a b : Grid64) (h : ¬ fits64 (a.lo.toInt - b.hi.toInt) ∨ ¬ fits64 (a.hi.toInt - b.lo.toInt)) :
    mh64 u a b = none ∧ mhWithFallback u a b = gridMH (widen64 u) (widen64 a) (widen64 b) := by
  exact ⟨(bank_mh64_failure_iff _ _ _).mpr ((bank_subtract64_failure_iff _ _).mpr h), mh_fallback_refines _ _ _⟩

end AxiomInfer.Numerics

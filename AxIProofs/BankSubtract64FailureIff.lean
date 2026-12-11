import AxiomInfer.Numerics.NativeContract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_subtract64_failure_iff (a b : Grid64) : subtract64 a b = none ↔
    ¬ fits64 (a.lo.toInt - b.hi.toInt) ∨ ¬ fits64 (a.hi.toInt - b.lo.toInt) := by
  rw [← checked_sub64_none, ← checked_sub64_none]
  unfold subtract64
  split
  next lo hi hl hh => simp [hl, hh]
  next h =>
    constructor
    · intro _
      cases hl : checkedSub64 a.lo b.hi with
      | none => exact Or.inl rfl
      | some lo =>
        cases hh : checkedSub64 a.hi b.lo with
        | none => exact Or.inr rfl
        | some hi => exact False.elim (h lo hi hl hh)
    · intro _
      rfl

end AxiomInfer.Numerics

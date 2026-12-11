import AxiomInfer.Numerics.NativeContract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_mh64_failure_iff (u a b : Grid64) : mh64 u a b = none ↔ subtract64 a b = none := by
  cases h : subtract64 a b <;> simp [mh64, h]

end AxiomInfer.Numerics

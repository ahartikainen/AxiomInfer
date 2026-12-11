import AxiomInfer.Numerics.NativeContract
import AxIProofs.BankNarrow64ExactIff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_checked_sub64_exact_iff (a b c : Int64) : checkedSub64 a b = some c ↔ c.toInt = a.toInt - b.toInt := by
  rw [checked_sub64_exact, bank_narrow64_exact_iff]

end AxiomInfer.Numerics

import AxIProofs.BankNativeStepToRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_native_run_composition {T R : Type*} (step : T → R → Option T) (rs ss : List R) (s : T) : bridgeRun step (rs++ss) s = (bridgeRun step rs s).bind (bridgeRun step ss) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => cases h : step s r <;> simp [bridgeRun,h,ih]

end AxiomInfer.Execution

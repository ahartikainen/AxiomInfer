import AxiomInfer.Execution.Random
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_native_failure_preserved {T X R : Type*} (decode : T → X) (native : T → R → Option T) (ref : X → R → Option X)
    (h : ∀ s r, (native s r).map decode = ref (decode s) r) (s : T) (r : R) :
    native s r = none ↔ ref (decode s) r = none := by
  rw [← h]
  cases native s r <;> simp

end AxiomInfer.Execution

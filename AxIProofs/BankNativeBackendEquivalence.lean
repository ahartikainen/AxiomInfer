import AxIProofs.BankNativeStepToRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_native_backend_equivalence {T U X R : Type*} (f : T → X) (g : U → X) (a : T → R → Option T) (b : U → R → Option U) (ref : X → R → Option X)
    (ha : ∀ s r, (a s r).map f = ref (f s) r) (hb : ∀ s r, (b s r).map g = ref (g s) r)
    (s : T) (t : U) (h : f s = g t) (rs : List R) : (bridgeRun a rs s).map f = (bridgeRun b rs t).map g := by
  rw [bank_native_step_to_run f a ref ha, bank_native_step_to_run g b ref hb, h]

end AxiomInfer.Execution

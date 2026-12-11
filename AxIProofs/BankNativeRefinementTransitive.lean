import AxiomInfer.Execution.Random
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_native_refinement_transitive {T X Y R : Type*} (f : T → X) (g : X → Y) (a : T → R → Option T) (b : X → R → Option X) (c : Y → R → Option Y)
    (hab : ∀ s r, (a s r).map f = b (f s) r) (hbc : ∀ s r, (b s r).map g = c (g s) r) (s : T) (r : R) :
    (a s r).map (g ∘ f) = c (g (f s)) r := by
  rw [← hbc, ← hab]
  cases a s r <;> rfl

end AxiomInfer.Execution

import AxiomInfer.Variational.StochasticRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank_stochastic_run_step_refinement {T X N : Type*} (step : T → N → Option T) (ref : X → N → X) (rel : T → X → Prop)
    (hs : ∀ s x n o, rel s x → step s n = some o → rel o (ref x n))
    (ns : List N) (s o : T) (x : X) (h : rel s x) (ho : stochasticRun step ns s = some o) :
    rel o (ns.foldl ref x) := by
  induction ns generalizing s x with
  | nil => simp [stochasticRun] at ho; subst o; exact h
  | cons n ns ih =>
    cases he : step s n with
    | none => simp [stochasticRun,he] at ho
    | some t => exact ih t (ref x n) (hs s x n t h he) (by simpa [stochasticRun,he] using ho)

end AxiomInfer.Variational

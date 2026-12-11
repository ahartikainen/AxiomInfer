import AxiomInfer.Variational.StochasticRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank_stochastic_run_chunking {T N : Type*} (step : T → N → Option T) (as bs : List N) (s : T) :
    stochasticRun step (as++bs) s = (stochasticRun step as s).bind (stochasticRun step bs) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => cases h : step s a <;> simp [stochasticRun,h,ih]

end AxiomInfer.Variational

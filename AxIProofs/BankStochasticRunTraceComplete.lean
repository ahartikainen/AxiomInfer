import AxiomInfer.Variational.StochasticRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank_stochastic_run_trace_complete {T N : Type*} (step : T → N → Option T) (ns : List N) (s out : T) :
    StochasticTrace step ns s out → stochasticRun step ns s = some out := by
  intro h
  induction h with
  | nil s => rfl
  | cons s next out noise rest hs ht ih => simp [stochasticRun,hs,ih]

end AxiomInfer.Variational

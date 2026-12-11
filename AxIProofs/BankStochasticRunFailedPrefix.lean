import AxiomInfer.Variational.StochasticRun
import AxIProofs.BankStochasticRunChunking
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank_stochastic_run_failed_prefix {T N : Type*} (step : T → N → Option T) (as bs : List N) (s : T) (h : stochasticRun step as s = none) :
    stochasticRun step (as++bs) s = none := by
  simp [bank_stochastic_run_chunking,h]

end AxiomInfer.Variational

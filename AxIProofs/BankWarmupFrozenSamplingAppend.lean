import AxiomInfer.Execution.Random
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution

/-- Sampling uses the frozen tuning value. The caller must independently verify warmup. -/
def frozenSampleRun {T R P : Type*} (step : P → T → R → T) (p : P) (draws : List R) (s : T) : T :=
  draws.foldl (step p) s

theorem bank_warmup_frozen_sampling_append {T R P : Type*} (step : P → T → R → T) (p : P) (as bs : List R) (s : T) :
    frozenSampleRun step p (as++bs) s = frozenSampleRun step p bs (frozenSampleRun step p as s) := by
  simp [frozenSampleRun,List.foldl_append]

end AxiomInfer.Execution

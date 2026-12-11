import AxIProofs.BankWarmupFrozenSamplingAppend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



/-- The parameter lives in the executable state but a sampling step cannot change it. -/
def frozenSampleState {T R P : Type*} (step : P → T → R → T) (draws : List R) (state : P × T) : P × T :=
  draws.foldl (fun st r => (st.1, step st.1 st.2 r)) state

theorem bank_warmup_frozen_sampling_independence {T R P : Type*} (step : P → T → R → T)
    (p : P) (s : T) (ds : List R) : frozenSampleState step ds (p,s) = (p, frozenSampleRun step p ds s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons r rs ih => simpa [frozenSampleState, frozenSampleRun, List.foldl] using ih (step p s r)

end AxiomInfer.Execution

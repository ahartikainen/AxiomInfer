import AxiomInfer.Execution.Random
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution

/-- Portable, ordered reference semantics for a finite input tape. No Rust correspondence is assumed. -/
def bridgeRun {S R : Type*} (step : S → R → Option S) : List R → S → Option S
  | [], s => some s
  | r :: rs, s => (step s r).bind (bridgeRun step rs)

theorem bank_native_step_to_run {T X R : Type*} (decode : T → X) (native : T → R → Option T) (ref : X → R → Option X)
    (h : ∀ s r, (native s r).map decode = ref (decode s) r) (rs : List R) (s : T) :
    (bridgeRun native rs s).map decode = bridgeRun ref rs (decode s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have he := h s r
    cases hn : native s r with
    | none => simp [hn] at he; simp [bridgeRun,hn,← he]
    | some t => simp [hn] at he; simp [bridgeRun,hn,← he,ih]

end AxiomInfer.Execution

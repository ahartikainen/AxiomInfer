import AxiomInfer.Numerics.Word64
import AxiomInfer.Execution.Random

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- Use a word result when available, otherwise compute exactly on the same
integer inputs. Overflow is never confused with an MH rejection. -/
def mhWithFallback (u a b : Grid64) : Decision :=
  match mh64 u a b with
  | some d => d
  | none => gridMH (widen64 u) (widen64 a) (widen64 b)

theorem mh_fallback_refines (u a b : Grid64) :
    mhWithFallback u a b = gridMH (widen64 u) (widen64 a) (widen64 b) := by
  unfold mhWithFallback
  split
  next d h => exact (mh64_refines u a b d h).symm
  next => rfl

/-- A precision policy is a bounded list of attempts. These are grid
fraction-bit budgets, not assertions about IEEE significand accuracy. -/
def firstDecisive (eval : Nat → Decision) : List Nat → Option (Nat × Decision)
  | [] => none
  | p :: ps =>
    match eval p with
    | .ambiguous => firstDecisive eval ps
    | .accept => some (p, .accept)
    | .reject => some (p, .reject)

theorem decisive_selected (eval : Nat → Decision) (ps : List Nat) (p : Nat) (d : Decision)
    (h : firstDecisive eval ps = some (p,d)) : p ∈ ps ∧ eval p = d ∧ d ≠ .ambiguous := by
  induction ps with
  | nil => simp [firstDecisive] at h
  | cons q qs ih =>
    cases he : eval q <;> simp [firstDecisive, he] at h
    · rcases h with ⟨rfl, rfl⟩
      simp [he]
    · rcases h with ⟨rfl, rfl⟩
      simp [he]
    · have hh := ih h
      exact ⟨List.mem_cons_of_mem _ hh.1, hh.2⟩

theorem decisive_none_iff (eval : Nat → Decision) (ps : List Nat) :
    firstDecisive eval ps = none ↔ ∀ p ∈ ps, eval p = .ambiguous := by
  induction ps with
  | nil => simp [firstDecisive]
  | cons p ps ih =>
    cases h : eval p <;> simp [firstDecisive, h, ih]

/-- An attempt receives the same logical random address and a grid budget.
The oracle contract must concern one fixed ideal log-uniform variate at
that address and the same original/proposed state at every precision. -/
structure DecisionInputs where
  logU : GridInterval
  oldEnergy : GridInterval
  newEnergy : GridInterval

def evaluateAttempt (attempt : Execution.DrawAddress → Nat → DecisionInputs)
    (address : Execution.DrawAddress) (p : Nat) : Decision :=
  let input := attempt address p
  gridMH input.logU input.oldEnergy input.newEnergy

def decideWithEscalation (attempt : Execution.DrawAddress → Nat → DecisionInputs)
    (address : Execution.DrawAddress) (budgets : List Nat) : Option (Nat × Decision) :=
  firstDecisive (evaluateAttempt attempt address) budgets

def AttemptSound (attempt : Execution.DrawAddress → Nat → DecisionInputs)
    (address : Execution.DrawAddress) (p : Nat) (u old new : ℝ) : Prop :=
  let a := attempt address p
  Contains (gridEnclosure p a.logU) u ∧
  Contains (gridEnclosure p a.oldEnergy) old ∧
  Contains (gridEnclosure p a.newEnergy) new

theorem escalation_accept_sound (attempt : Execution.DrawAddress → Nat → DecisionInputs)
    (address : Execution.DrawAddress) (budgets : List Nat) (p : Nat) (u old new : ℝ)
    (cert : ∀ q ∈ budgets, AttemptSound attempt address q u old new)
    (h : decideWithEscalation attempt address budgets = some (p,.accept)) : u ≤ min 0 (old-new) := by
  have hh := decisive_selected (evaluateAttempt attempt address) budgets p .accept h
  have hc := cert p hh.1
  exact grid_mh_accept_sound p _ _ _ u old new hc.1 hc.2.1 hc.2.2 hh.2.1

theorem escalation_reject_sound (attempt : Execution.DrawAddress → Nat → DecisionInputs)
    (address : Execution.DrawAddress) (budgets : List Nat) (p : Nat) (u old new : ℝ)
    (cert : ∀ q ∈ budgets, AttemptSound attempt address q u old new)
    (h : decideWithEscalation attempt address budgets = some (p,.reject)) : min 0 (old-new) < u := by
  have hh := decisive_selected (evaluateAttempt attempt address) budgets p .reject h
  have hc := cert p hh.1
  exact grid_mh_reject_sound p _ _ _ u old new hc.1 hc.2.1 hc.2.2 hh.2.1

theorem escalation_exhausted (attempt : Execution.DrawAddress → Nat → DecisionInputs)
    (address : Execution.DrawAddress) (budgets : List Nat) :
    decideWithEscalation attempt address budgets = none ↔
      ∀ p ∈ budgets, evaluateAttempt attempt address p = .ambiguous :=
  decisive_none_iff _ _

end AxiomInfer.Numerics

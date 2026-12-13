import AxiomInferPreRustReference.Adaptive

set_option autoImplicit false
namespace AxiomInfer.PreRustReference
open Lean

local instance : ToJson ℚ := ⟨fun q => toJson (q.num,q.den)⟩
local instance : FromJson ℚ := ⟨fun j => do
  let (n,d) ← (fromJson? j : Except String (Int × Nat))
  match decodeRat n d with
  | some q => pure q
  | none => throw "noncanonical rational"⟩

deriving instance ToJson, FromJson for ExpBudget, AdaptiveConfig, AdaptiveState, Diagnostic

/-- The trace is part of the mathematical reference state; diagnostics are not
silently dropped at a checkpoint boundary. -/
structure AdaptiveSession where
  state : AdaptiveState
  diagnostics : List Diagnostic
  deriving DecidableEq, Repr, ToJson, FromJson

def Diagnostic.valid (d : Diagnostic) : Bool :=
  decide (0 < d.stepSize ∧ 0 < d.mass ∧ 0 ≤ d.acceptStat ∧ d.acceptStat ≤ 1)

def AdaptiveSession.valid (c : AdaptiveConfig) (s : AdaptiveSession) : Bool :=
  s.state.valid c && s.diagnostics.length == s.state.warmup.cursor &&
  s.diagnostics.all Diagnostic.valid &&
  (s.diagnostics.filter Diagnostic.accepted).length == s.state.accepted

/-- Reject foreign logical addresses and duplicate entries. A missing entry is
not a rejection: a later step that needs it returns none. -/
def adaptiveTapeValid (c : AdaptiveConfig) (t : FiniteTape) : Bool :=
  tapeValid t && t.all (fun e => e.address.run == c.identity.run &&
    e.address.chain == c.identity.chain && e.address.lane == 0 && e.address.purpose ≤ 1)

def sessionStart (c : AdaptiveConfig) (q : ℚ) : Option AdaptiveSession :=
  (adaptiveStart c q).map (fun s => ⟨s,[]⟩)

def sessionStep (c : AdaptiveConfig) (tape : FiniteTape) (s : AdaptiveSession) : Option AdaptiveSession := do
  if !(c.valid && adaptiveTapeValid c tape && s.valid c) then none else
  let (x,d) ← adaptiveStep c (tapeSource tape) s.state
  let out : AdaptiveSession := ⟨x,s.diagnostics++[d]⟩
  if out.valid c then some out else none

def sessionRun (c : AdaptiveConfig) (tape : FiniteTape) (s : AdaptiveSession) : Nat → Option AdaptiveSession
  | 0 => if c.valid && adaptiveTapeValid c tape && s.valid c then some s else none
  | n+1 => (sessionStep c tape s).bind (fun t => sessionRun c tape t n)

theorem session_step_valid (c : AdaptiveConfig) (t : FiniteTape) (s r : AdaptiveSession)
    (h : sessionStep c t s = some r) : r.valid c = true := by
  simp only [sessionStep] at h
  split at h
  · contradiction
  · cases hr : adaptiveStep c (tapeSource t) s.state with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨x,d⟩
      rw [hr] at h
      change (if AdaptiveSession.valid c ⟨x,s.diagnostics++[d]⟩ then some ⟨x,s.diagnostics++[d]⟩ else none) = some r at h
      split at h
      · cases h; assumption
      · contradiction

theorem session_step_trace (c : AdaptiveConfig) (t : FiniteTape) (s r : AdaptiveSession)
    (h : sessionStep c t s = some r) :
    ∃ d : Diagnostic, adaptiveStep c (tapeSource t) s.state = some (r.state,d) ∧ r.diagnostics = s.diagnostics++[d] := by
  simp only [sessionStep] at h
  split at h
  · contradiction
  · cases hr : adaptiveStep c (tapeSource t) s.state with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨x,d⟩
      rw [hr] at h
      change (if AdaptiveSession.valid c ⟨x,s.diagnostics++[d]⟩ then some ⟨x,s.diagnostics++[d]⟩ else none) = some r at h
      split at h
      · cases h; exact ⟨d,rfl,rfl⟩
      · contradiction

theorem session_run_reject (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession) (n : Nat)
    (h : (c.valid && adaptiveTapeValid c t && s.valid c) = false) : sessionRun c t s n = none := by
  cases n <;> simp [sessionRun,sessionStep,h]

theorem session_run_append (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession) (n m : Nat) :
    sessionRun c t s (n+m) = (sessionRun c t s n).bind (fun r => sessionRun c t r m) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add]
    cases hv : c.valid && adaptiveTapeValid c t && s.valid c with
    | false => simp [sessionRun,hv,session_run_reject c t s m hv]
    | true => simp [sessionRun,hv]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [sessionRun]
    cases sessionStep c t s with
    | none => rfl
    | some r => exact ih r

theorem session_failed_prefix (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession) (n m : Nat)
    (h : sessionRun c t s n = none) : sessionRun c t s (n+m) = none := by
  rw [session_run_append,h]; rfl

theorem session_run_valid (c : AdaptiveConfig) (t : FiniteTape) (s r : AdaptiveSession) (n : Nat)
    (hs : s.valid c = true) (h : sessionRun c t s n = some r) : r.valid c = true := by
  induction n generalizing s with
  | zero =>
    simp only [sessionRun] at h
    split at h
    · cases h; exact hs
    · contradiction
  | succ n ih =>
    simp only [sessionRun] at h
    cases hx : sessionStep c t s with
    | none => simp [hx] at h
    | some x => exact ih x (session_step_valid c t s x hx) (by simpa [hx] using h)

theorem session_invalid_tape (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession)
    (h : adaptiveTapeValid c t = false) : sessionStep c t s = none := by simp [sessionStep,h]

/-- The entire configuration (including numerical policy), exact finite tape,
state, and diagnostics are serialized. Canonical encoding is compatibility
checking, not cryptographic authentication. -/
structure AdaptiveCheckpoint where
  version : Nat
  config : AdaptiveConfig
  tape : FiniteTape
  session : AdaptiveSession
  deriving DecidableEq, Repr, ToJson, FromJson

def saveAdaptive (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession) : AdaptiveCheckpoint := ⟨1,c,t,s⟩

def restoreAdaptive (c : AdaptiveConfig) (t : FiniteTape) (w : AdaptiveCheckpoint) : Option AdaptiveSession :=
  if w.version == 1 && w.config == c && w.tape == t && c.valid && adaptiveTapeValid c t && w.session.valid c
  then some w.session else none

theorem restore_adaptive_saved (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession)
    (hc : c.valid = true) (ht : adaptiveTapeValid c t = true) (hs : s.valid c = true) :
    restoreAdaptive c t (saveAdaptive c t s) = some s := by simp [restoreAdaptive,saveAdaptive,hc,ht,hs]

theorem restore_adaptive_config (c : AdaptiveConfig) (t : FiniteTape) (w : AdaptiveCheckpoint)
    (h : w.config ≠ c) : restoreAdaptive c t w = none := by simp [restoreAdaptive,h]

theorem restore_adaptive_tape (c : AdaptiveConfig) (t : FiniteTape) (w : AdaptiveCheckpoint)
    (h : w.tape ≠ t) : restoreAdaptive c t w = none := by simp [restoreAdaptive,h]

theorem restore_adaptive_version (c : AdaptiveConfig) (t : FiniteTape) (w : AdaptiveCheckpoint)
    (h : w.version ≠ 1) : restoreAdaptive c t w = none := by simp [restoreAdaptive,h]

theorem restore_adaptive_invalid (c : AdaptiveConfig) (t : FiniteTape) (w : AdaptiveCheckpoint)
    (h : w.session.valid c = false) : restoreAdaptive c t w = none := by simp [restoreAdaptive,h]

theorem restore_adaptive_resume (c : AdaptiveConfig) (t : FiniteTape) (s mid : AdaptiveSession) (n m : Nat)
    (hc : c.valid = true) (ht : adaptiveTapeValid c t = true) (hs : s.valid c = true)
    (hr : sessionRun c t s n = some mid) :
    sessionRun c t s (n+m) = (restoreAdaptive c t (saveAdaptive c t mid)).bind (fun x => sessionRun c t x m) := by
  rw [session_run_append,hr,restore_adaptive_saved c t mid hc ht (session_run_valid c t s mid n hs hr)]

def saveAdaptiveText (c : AdaptiveConfig) (t : FiniteTape) (s : AdaptiveSession) : String :=
  (toJson (saveAdaptive c t s)).compress

def restoreAdaptiveText (c : AdaptiveConfig) (t : FiniteTape) (text : String) : Option AdaptiveSession := do
  let j ← (Json.parse text).toOption
  let w ← (fromJson? j : Except String AdaptiveCheckpoint).toOption
  if (toJson w).compress != text then none else restoreAdaptive c t w

end AxiomInfer.PreRustReference

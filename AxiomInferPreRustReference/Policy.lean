import AxiomInferPreRustReference.Execution
import AxiomInferFiniteReference.Bootstrap
import Lean.Data.Json

set_option autoImplicit false
namespace AxiomInfer.PreRustReference
open Lean

/-- Finite two-state linear annealing bridge. The initial measure is uniform
and the terminal unnormalized weights are positive likelihoods. -/
def bridge (l : ℚ) (t : ℚ) : ℚ := (1-t)+t*l

theorem bridge_positive (l t : ℚ) (hl : 0 < l) (ht : 0 ≤ t ∧ t ≤ 1) : 0 < bridge l t := by
  unfold bridge
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hl)

def ratio (l a b : ℚ) : ℚ := bridge l b / bridge l a

theorem ratio_telescope (l a b c : ℚ) (ha : bridge l a ≠ 0) (hb : bridge l b ≠ 0) :
    ratio l a b * ratio l b c = ratio l a c := by
  unfold ratio; field_simp [ha,hb]

def incremental (l : FiniteReference.Pair) (a b : ℚ) : FiniteReference.Stage :=
  ⟨⟨ratio l.zero a b,ratio l.one a b⟩,none⟩

theorem incremental_valid (l : FiniteReference.Pair) (a b : ℚ)
    (hl : 0 < l.zero ∧ 0 < l.one) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (incremental l a b).valid = true := by
  simp [incremental,FiniteReference.Stage.valid,ratio,
    le_of_lt (div_pos (bridge_positive l.zero b hl.1 hb) (bridge_positive l.zero a hl.1 ha)),
    le_of_lt (div_pos (bridge_positive l.one b hl.2 hb) (bridge_positive l.one a hl.2 ha))]

/-- ESS/N, computed on pilot particles only. Empty pilots are rejected by the scheduler. -/
def essFraction (weights : List ℚ) : ℚ := weights.sum^2/((weights.length : ℚ)*(weights.map (fun x => x^2)).sum)

def admissible (l : FiniteReference.Pair) (pilot : List Bool) (threshold a b : ℚ) : Bool :=
  decide (a < b ∧ b ≤ 1 ∧ threshold ≤ essFraction (pilot.map (incremental l a b).likelihood.at))

/-- Pick the first admissible point from the fixed priority-ordered grid. Grid exhaustion
or failure to reach 1 returns none rather than an invented schedule. -/
def chooseBeta (l : FiniteReference.Pair) (pilot : List Bool) (threshold a : ℚ) (grid : List ℚ) : Option ℚ :=
  grid.find? (admissible l pilot threshold a)

def chooseSchedule (l : FiniteReference.Pair) (pilot : List Bool) (threshold : ℚ) (grid : List ℚ) (a : ℚ) : Nat → Option (List ℚ)
  | 0 => if a = 1 then some [] else none
  | n+1 => if a = 1 then some [] else
    match chooseBeta l pilot threshold a grid with
    | none => none
    | some b => (chooseSchedule l pilot threshold grid b n).map (List.cons b)

def ValidSchedule (a : ℚ) : List ℚ → Prop
  | [] => a = 1
  | b::bs => a < b ∧ b ≤ 1 ∧ ValidSchedule b bs

theorem choose_beta_admissible (l : FiniteReference.Pair) (pilot : List Bool) (threshold a b : ℚ)
    (grid : List ℚ) (h : chooseBeta l pilot threshold a grid = some b) :
    a < b ∧ b ≤ 1 ∧ threshold ≤ essFraction (pilot.map (incremental l a b).likelihood.at) := by
  exact of_decide_eq_true (List.find?_some (p := admissible l pilot threshold a) h)

theorem choose_schedule_valid (l : FiniteReference.Pair) (pilot : List Bool) (threshold : ℚ)
    (grid : List ℚ) (a : ℚ) (n : Nat) (bs : List ℚ)
    (h : chooseSchedule l pilot threshold grid a n = some bs) : ValidSchedule a bs := by
  induction n generalizing a bs with
  | zero =>
    simp only [chooseSchedule] at h
    split at h
    · cases h; assumption
    · contradiction
  | succ n ih =>
    simp only [chooseSchedule] at h
    split at h
    · cases h; assumption
    · cases hb : chooseBeta l pilot threshold a grid with
      | none => simp [hb] at h
      | some b =>
        simp only [hb] at h
        cases hr : chooseSchedule l pilot threshold grid b n with
        | none => simp [hr] at h
        | some rest =>
          simp [hr] at h
          subst bs
          have ha := choose_beta_admissible l pilot threshold a b grid hb
          exact ⟨ha.1,ha.2.1,ih b rest hr⟩

structure PilotPlan where
  likelihood : FiniteReference.Pair
  pilot : List Bool
  threshold : ℚ
  grid : List ℚ
  budget : Nat
  deriving DecidableEq, Repr

def PilotPlan.freeze (p : PilotPlan) : Option (List ℚ) :=
  if p.pilot.isEmpty || p.likelihood.zero ≤ 0 || p.likelihood.one ≤ 0 || p.threshold ≤ 0 || 1 < p.threshold then none
  else chooseSchedule p.likelihood p.pilot p.threshold p.grid 0 p.budget

def stages (l : FiniteReference.Pair) (a : ℚ) : List ℚ → List FiniteReference.Stage
  | [] => []
  | b::bs => incremental l a b :: stages l b bs

/-- No production particle or draw is an argument to freeze. The schedule
is checked and the exact finite bootstrap runner consumes one tape per stage. -/
def production (p : PilotPlan) (frozen : List ℚ) (x : FiniteReference.Result) (t : List FiniteReference.Tape) : Option FiniteReference.Result :=
  if p.freeze != some frozen || t.length != frozen.length then none else
  FiniteReference.run ((stages p.likelihood 0 frozen).zip t) x

theorem production_wrong_schedule (p : PilotPlan) (f : List ℚ) (x : FiniteReference.Result) (t : List FiniteReference.Tape)
    (h : p.freeze ≠ some f) : production p f x t = none := by simp [production,h]

theorem stages_length (l : FiniteReference.Pair) (a : ℚ) (bs : List ℚ) : (stages l a bs).length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [stages,ih]

theorem incremental_backward (l : FiniteReference.Pair) (a b : ℚ) (f : Bool → ℚ) (k : Bool) :
    FiniteReference.backward (incremental l a b) f k = ratio (l.at k) a b * f k := by
  cases k <;> simp [FiniteReference.backward,FiniteReference.bernoulliMean,FiniteReference.Stage.childTrue,
    FiniteReference.indicator,FiniteReference.Pair.at,incremental]

theorem schedule_backward (l : FiniteReference.Pair) (hl : 0 < l.zero ∧ 0 < l.one)
    (a : ℚ) (bs : List ℚ) (ha : 0 ≤ a ∧ a ≤ 1) (hs : ValidSchedule a bs) (f : Bool → ℚ) (k : Bool) :
    FiniteReference.backwardRun (stages l a bs) f k = ratio (l.at k) a 1 * f k := by
  have hk : 0 < l.at k := by
    cases k
    · exact hl.1
    · exact hl.2
  induction bs generalizing a with
  | nil =>
    change a = 1 at hs
    subst a
    have hn : bridge (l.at k) 1 ≠ 0 := ne_of_gt (bridge_positive _ _ hk (by norm_num))
    simp [stages,FiniteReference.backwardRun,ratio,hn]
  | cons b bs ih =>
    change a < b ∧ b ≤ 1 ∧ ValidSchedule b bs at hs
    have hb : 0 ≤ b ∧ b ≤ 1 := ⟨le_trans ha.1 (le_of_lt hs.1),hs.2.1⟩
    simp only [stages,FiniteReference.backwardRun,incremental_backward]
    rw [ih b hb hs.2.2,← mul_assoc,ratio_telescope _ _ _ _ (ne_of_gt (bridge_positive _ _ hk ha)) (ne_of_gt (bridge_positive _ _ hk hb))]

theorem scheduled_evidence (l : FiniteReference.Pair) (hl : 0 < l.zero ∧ 0 < l.one)
    (bs : List ℚ) (hs : ValidSchedule 0 bs) (n : Nat) (hn : 0 < n)
    (law : FiniteReference.Law FiniteReference.Result) (h : FiniteReference.hmmLaw (1/2) n (stages l 0 bs) = some law) :
    FiniteReference.expect law FiniteReference.Result.evidence = (l.zero+l.one)/2 := by
  rw [FiniteReference.hmm_evidence_unbiased _ _ hn _ _ h]
  unfold FiniteReference.bernoulliMean
  rw [schedule_backward l hl 0 bs (by norm_num) hs (fun _ => 1) false,
      schedule_backward l hl 0 bs (by norm_num) hs (fun _ => 1) true]
  simp [ratio,bridge,FiniteReference.Pair.at]
  ring

/-- Rotated symmetric form U diag(x,y) U^T for the rational orthogonal
matrix [[a,-b],[b,a]]. Repeated eigenvalues are basis independent. -/
def rotate (a b x y : ℚ) : Sym2 := ⟨a^2*x+b^2*y,a*b*(x-y),b^2*x+a^2*y⟩

theorem rotated_det (a b x y : ℚ) (h : a^2+b^2 = 1) : (rotate a b x y).det = x*y := by
  simp only [rotate,Sym2.det]
  calc
    _ = (a^2+b^2)^2*x*y := by ring
    _ = _ := by rw [h]; ring

theorem rotated_repeated (a b x : ℚ) (h : a^2+b^2 = 1) : rotate a b x x = ⟨x,0,x⟩ := by
  have ha : a^2*x+b^2*x = x := by rw [← add_mul,h,one_mul]
  have hb : b^2*x+a^2*x = x := by linarith
  simp [rotate,ha,hb]

theorem rotated_spd (a b x y : ℚ) (h : a^2+b^2 = 1) (hx : 0 < x) (hy : 0 < y) :
    (rotate a b x y).spd = true := by
  have hp : 0 < a^2*x+b^2*y := by
    have hmin : 0 < min x y := lt_min hx hy
    have h1 := mul_le_mul_of_nonneg_left (min_le_left x y) (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right x y) (sq_nonneg b)
    have he : a^2*min x y+b^2*min x y = min x y := by rw [← add_mul,h,one_mul]
    linarith
  unfold Sym2.spd
  rw [rotated_det a b x y h]
  exact decide_eq_true ⟨hp,mul_pos hx hy⟩

/-- Structural address: precision is deliberately not part of this key.
The caller supplies the source function and its law separately. -/
structure Address where
  run : Nat
  chain : Nat
  transition : Nat
  purpose : Nat
  lane : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

abbrev Source := Address → Option ℚ

def draw (s : Source) (a : Address) (_precision : Nat) : Option ℚ := s a

theorem retry_same_draw (s : Source) (a : Address) (p q : Nat) : draw s a p = draw s a q := rfl

theorem draw_map_append (s : Source) (p : Nat) (as bs : List Address) :
    (as++bs).map (fun a => draw s a p) = as.map (fun a => draw s a p) ++ bs.map (fun a => draw s a p) := by simp

/-- Fixed, bounded standard-normal HMC reference with external exact log
uniform and momentum tape. This is not a continuous source implementation. -/
structure HMCConfig where
  run : Nat
  chain : Nat
  sourceId : String
  stepSize : ℚ
  leaps : Nat
  deriving DecidableEq, Repr

def HMCConfig.valid (c : HMCConfig) : Bool := c.sourceId != "" && decide (0 < c.stepSize) && c.leaps > 0 && c.leaps ≤ 1024

def HMCConfig.addr (c : HMCConfig) (k purpose : Nat) : Address := ⟨c.run,c.chain,k,purpose,0⟩

structure HMCState where
  q : ℚ
  cursor : Nat
  accepted : Nat
  deriving DecidableEq, Repr

def HMCState.valid (s : HMCState) : Bool := s.accepted ≤ s.cursor

def integrate (h : ℚ) (s : Phase) : Nat → Phase
  | 0 => s
  | n+1 => integrate h (leap h s) n

def hmcStep (c : HMCConfig) (source : Source) (s : HMCState) (precision : Nat) : Option HMCState := do
  if !(c.valid && s.valid) then none else
  let p ← draw source (c.addr s.cursor 0) precision
  let u ← draw source (c.addr s.cursor 1) precision
  if 0 ≤ u then none else
  let start : Phase := ⟨s.q,p⟩
  let finish := integrate c.stepSize start c.leaps
  let accept := decide (u ≤ energy start-energy finish)
  pure ⟨if accept then finish.q else s.q,s.cursor+1,s.accepted+(if accept then 1 else 0)⟩

theorem hmc_precision_same (c : HMCConfig) (s : Source) (x : HMCState) (p q : Nat) :
    hmcStep c s x p = hmcStep c s x q := rfl

def hmcRun (c : HMCConfig) (source : Source) (s : HMCState) : List Nat → Option HMCState
  | [] => some s
  | p::ps => (hmcStep c source s p).bind (fun t => hmcRun c source t ps)

theorem hmc_run_append (c : HMCConfig) (source : Source) (s : HMCState) (a b : List Nat) :
    hmcRun c source s (a++b) = (hmcRun c source s a).bind (fun t => hmcRun c source t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append,hmcRun]
    cases hmcStep c source s p with
    | none => rfl
    | some t => exact ih t

theorem hmc_failed_prefix (c : HMCConfig) (source : Source) (s : HMCState) (a b : List Nat)
    (h : hmcRun c source s a = none) : hmcRun c source s (a++b) = none := by rw [hmc_run_append,h]; rfl

/-- Canonical rational wire pair. Only exact reduced rationals are admitted. -/
def decodeRat (n : Int) (d : Nat) : Option ℚ :=
  let q := mkRat n d
  if d != 0 && q.num == n && q.den == d then some q else none

theorem decode_rat_roundtrip (q : ℚ) : decodeRat q.num q.den = some q := by
  simp [decodeRat,Rat.mkRat_self,q.den_nz]

local instance : ToJson ℚ := ⟨fun q => toJson (q.num,q.den)⟩
local instance : FromJson ℚ := ⟨fun j => do
  let (n,d) ← (fromJson? j : Except String (Int × Nat))
  match decodeRat n d with
  | some q => pure q
  | none => throw "noncanonical rational"⟩

-- Explicit schema: standard-normal model and fixed HMC policy are version 1.
structure HMCCheckpoint where
  version : Nat
  run : Nat
  chain : Nat
  sourceId : String
  stepSize : ℚ
  leaps : Nat
  q : ℚ
  cursor : Nat
  accepted : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

def saveHMC (c : HMCConfig) (s : HMCState) : HMCCheckpoint := ⟨1,c.run,c.chain,c.sourceId,c.stepSize,c.leaps,s.q,s.cursor,s.accepted⟩

def restoreHMC (c : HMCConfig) (w : HMCCheckpoint) : Option HMCState :=
  let s : HMCState := ⟨w.q,w.cursor,w.accepted⟩
  if c.valid && s.valid && w == saveHMC c s then some s else none

theorem hmc_restore_roundtrip (c : HMCConfig) (s : HMCState) (hc : c.valid = true) (hs : s.valid = true) :
    restoreHMC c (saveHMC c s) = some s := by simp [restoreHMC,saveHMC,hc,hs]

theorem hmc_restore_version (c : HMCConfig) (w : HMCCheckpoint) (h : w.version ≠ 1) : restoreHMC c w = none := by
  simp only [restoreHMC]
  split
  · rename_i hg
    have he := (Bool.and_eq_true_iff.mp hg).2
    have heq : w = saveHMC c ⟨w.q,w.cursor,w.accepted⟩ := by simpa using he
    exact False.elim (h (congrArg HMCCheckpoint.version heq))
  · rfl

def saveHMCText (c : HMCConfig) (s : HMCState) : String := (toJson (saveHMC c s)).compress

def restoreHMCText (c : HMCConfig) (text : String) : Option HMCState := do
  let j ← (Json.parse text).toOption
  let w ← (fromJson? j : Except String HMCCheckpoint).toOption
  if (toJson w).compress != text then none else restoreHMC c w

structure Entry where
  address : Address
  value : ℚ
  deriving DecidableEq, Repr, ToJson, FromJson

abbrev FiniteTape := List Entry

def tapeValid (t : FiniteTape) : Bool := (t.map Entry.address).Nodup

def tapeSource (t : FiniteTape) : Source := fun a =>
  (t.find? (fun e => e.address == a)).map Entry.value

theorem tape_source_head (e : Entry) (t : FiniteTape) : tapeSource (e::t) e.address = some e.value := by
  simp [tapeSource]

theorem tape_source_skip (e : Entry) (t : FiniteTape) (a : Address) (h : e.address ≠ a) :
    tapeSource (e::t) a = tapeSource t a := by simp [tapeSource,h]

def checkedRun (c : HMCConfig) (tape : FiniteTape) (s : HMCState) (ps : List Nat) : Option HMCState :=
  if c.valid && tapeValid tape && s.valid then hmcRun c (tapeSource tape) s ps else none

theorem checked_run_invalid_tape (c : HMCConfig) (tape : FiniteTape) (s : HMCState) (ps : List Nat)
    (h : tapeValid tape = false) : checkedRun c tape s ps = none := by simp [checkedRun,h]

/-- Source-bound finite tape checkpoint. Stores the actual canonical tape,
not just a caller-supplied identifier. This checks compatibility, not
cryptographic authenticity of state or source. -/
structure BoundCheckpoint where
  state : HMCCheckpoint
  tape : FiniteTape
  deriving DecidableEq, Repr, ToJson, FromJson

def saveBound (c : HMCConfig) (t : FiniteTape) (s : HMCState) : BoundCheckpoint := ⟨saveHMC c s,t⟩

def restoreBound (c : HMCConfig) (t : FiniteTape) (w : BoundCheckpoint) : Option HMCState :=
  if tapeValid t && w.tape == t then restoreHMC c w.state else none

theorem bound_restore_roundtrip (c : HMCConfig) (t : FiniteTape) (s : HMCState)
    (hc : c.valid = true) (ht : tapeValid t = true) (hs : s.valid = true) :
    restoreBound c t (saveBound c t s) = some s := by simp [restoreBound,saveBound,ht,hmc_restore_roundtrip c s hc hs]

theorem bound_restore_wrong_tape (c : HMCConfig) (t : FiniteTape) (w : BoundCheckpoint)
    (h : w.tape ≠ t) : restoreBound c t w = none := by simp [restoreBound,h]

def saveBoundText (c : HMCConfig) (t : FiniteTape) (s : HMCState) : String := (toJson (saveBound c t s)).compress

def restoreBoundText (c : HMCConfig) (t : FiniteTape) (text : String) : Option HMCState := do
  let j ← (Json.parse text).toOption
  let w ← (fromJson? j : Except String BoundCheckpoint).toOption
  if (toJson w).compress != text then none else restoreBound c t w

end AxiomInfer.PreRustReference

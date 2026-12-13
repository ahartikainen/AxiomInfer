import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Data.Json

set_option autoImplicit false
namespace AxiomInfer.WarmupReference
open Lean

/-- Canonical rational wire pair. Reject zero denominators and non-reduced pairs. -/
def decodeRat (n : Int) (d : Nat) : Option ℚ :=
  let q := mkRat n d
  if d != 0 && q.num == n && q.den == d then some q else none

theorem decodeRat_roundtrip (q : ℚ) : decodeRat q.num q.den = some q := by
  simp [decodeRat, Rat.mkRat_self, q.den_nz]

local instance : ToJson ℚ := ⟨fun q => toJson (q.num, q.den)⟩
local instance : FromJson ℚ := ⟨fun j => do
  let (n,d) ← (fromJson? j : Except String (Int × Nat))
  match decodeRat n d with
  | some q => pure q
  | none => throw "noncanonical rational"⟩

structure Moments where
  n : Nat
  mean : ℚ
  m2 : ℚ
  deriving DecidableEq, Repr, ToJson, FromJson

def Moments.empty : Moments := ⟨0, 0, 0⟩

/-- Exact rational Welford update. No IEEE arithmetic claim. -/
def Moments.push (m : Moments) (x : ℚ) : Moments :=
  let t : ℚ := (m.n : ℚ) + 1
  let delta := x - m.mean
  ⟨m.n + 1, m.mean + delta / t, m.m2 + (m.n : ℚ) / t * delta^2⟩

/-- The state stores the exact first and raw second sums. These identities
also characterize the fold independently of the online update formula. -/
def Moments.sum (m : Moments) : ℚ := (m.n : ℚ) * m.mean
def Moments.sumSquares (m : Moments) : ℚ := m.m2 + (m.n : ℚ) * m.mean^2

theorem moments_sum_push (m : Moments) (x : ℚ) : (m.push x).sum = m.sum + x := by
  simp only [Moments.sum, Moments.push, Nat.cast_add, Nat.cast_one]
  have h : (m.n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem moments_sumSquares_push (m : Moments) (x : ℚ) :
    (m.push x).sumSquares = m.sumSquares + x^2 := by
  simp only [Moments.sumSquares, Moments.push, Nat.cast_add, Nat.cast_one]
  have h : (m.n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

def moments (xs : List ℚ) : Moments := xs.foldl Moments.push Moments.empty

theorem moments_fold_count (m : Moments) (xs : List ℚ) :
    (xs.foldl Moments.push m).n = m.n + xs.length := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, Moments.push, Nat.add_comm, Nat.add_left_comm]

theorem moments_fold_sum (m : Moments) (xs : List ℚ) :
    (xs.foldl Moments.push m).sum = m.sum + xs.sum := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, moments_sum_push, add_assoc]

theorem moments_fold_squares (m : Moments) (xs : List ℚ) :
    (xs.foldl Moments.push m).sumSquares = m.sumSquares + (xs.map (fun x => x^2)).sum := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, moments_sumSquares_push, add_assoc]

theorem moments_count (m : Moments) (x : ℚ) : (m.push x).n = m.n + 1 := rfl

theorem moments_m2_nonneg (m : Moments) (x : ℚ) (h : 0 ≤ m.m2) : 0 ≤ (m.push x).m2 := by
  change 0 ≤ m.m2 + (m.n : ℚ) / ((m.n : ℚ) + 1) * (x - m.mean)^2
  positivity

theorem moments_m2_monotone (m : Moments) (x : ℚ) : m.m2 ≤ (m.push x).m2 := by
  change m.m2 ≤ m.m2 + (m.n : ℚ) / ((m.n : ℚ) + 1) * (x - m.mean)^2
  exact le_add_of_nonneg_right (by positivity)

theorem moments_first (x : ℚ) : Moments.empty.push x = ⟨1, x, 0⟩ := by
  simp [Moments.push, Moments.empty]

theorem moments_repeated (m : Moments) :
    m.push m.mean = ⟨m.n + 1, m.mean, m.m2⟩ := by simp [Moments.push]

/-- With fewer than two observations retain the previous positive estimate. -/
def Moments.variance (m : Moments) (fallback floor : ℚ) : ℚ :=
  max floor (if m.n < 2 then fallback else m.m2 / ((m.n : ℚ) - 1))

theorem variance_floor (m : Moments) (f l : ℚ) : l ≤ m.variance f l := le_max_left _ _
theorem variance_positive (m : Moments) (f l : ℚ) (h : 0 < l) :
    0 < m.variance f l := lt_of_lt_of_le h (variance_floor m f l)

/-- Frozen rational coefficients stand for sqrt(t)/gamma and t^(-kappa).
The approximation of these real coefficients is outside this reference. -/
structure Gain where
  scale : ℚ
  averageWeight : ℚ
  closeWindow : Bool
  deriving DecidableEq, Repr, ToJson, FromJson

def Gain.valid (g : Gain) : Bool :=
  decide (0 < g.scale ∧ 0 < g.averageWeight ∧ g.averageWeight ≤ 1)

structure Plan where
  initialLog : ℚ
  initialDiagonal : List ℚ
  floor : ℚ
  target : ℚ
  mu : ℚ
  t0 : ℚ
  gains : List Gain
  deriving DecidableEq, Repr, ToJson, FromJson

def Plan.dim (p : Plan) : Nat := p.initialDiagonal.length

def Plan.valid (p : Plan) : Bool :=
  decide (0 < p.floor ∧ 0 < p.target ∧ p.target < 1 ∧ 0 < p.t0) &&
  p.initialDiagonal.all (fun v => decide (p.floor ≤ v)) && p.gains.all Gain.valid &&
  (p.gains.getLast?).all Gain.closeWindow

structure Dual where
  iter : Nat
  hbar : ℚ
  logStep : ℚ
  average : ℚ
  deriving DecidableEq, Repr, ToJson, FromJson

def blend (w old new : ℚ) : ℚ := (1-w)*old+w*new

theorem blend_bounds (w a b lo hi : ℚ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    lo ≤ blend w a b ∧ blend w a b ≤ hi := by
  unfold blend
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr ha.1),
      mul_nonneg hw (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr ha.2),
      mul_nonneg hw (sub_nonneg.mpr hb.2)]

def Dual.push (p : Plan) (g : Gain) (d : Dual) (accept : ℚ) : Dual :=
  let t := d.iter + 1
  let h := blend (1/((t : ℚ)+p.t0)) d.hbar (p.target-accept)
  let l := p.mu-g.scale*h
  ⟨t,h,l,blend g.averageWeight d.average l⟩

theorem dual_count (p : Plan) (g : Gain) (d : Dual) (a : ℚ) :
    (d.push p g a).iter = d.iter + 1 := rfl

theorem dual_log_monotone (p : Plan) (g : Gain) (d : Dual) (a b : ℚ)
    (hab : a ≤ b) (ht : 0 < p.t0) (hg : 0 ≤ g.scale) :
    (d.push p g a).logStep ≤ (d.push p g b).logStep := by
  let w : ℚ := 1 / (((d.iter + 1 : Nat) : ℚ) + p.t0)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have h : blend w d.hbar (p.target-b) ≤ blend w d.hbar (p.target-a) := by
    unfold blend
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hab _) hw) _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h hg) _

theorem dual_hbar_bounds (p : Plan) (g : Gain) (d : Dual) (a : ℚ)
    (ht : 0 < p.t0) (htarget : 0 ≤ p.target ∧ p.target ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : -1 ≤ d.hbar ∧ d.hbar ≤ 1) :
    -1 ≤ (d.push p g a).hbar ∧ (d.push p g a).hbar ≤ 1 := by
  let t : ℚ := ((d.iter+1 : Nat) : ℚ) + p.t0
  have ht1 : 1 ≤ t := by
    dsimp [t]
    rw [Nat.cast_add, Nat.cast_one]
    have hn : 0 ≤ (d.iter : ℚ) := by positivity
    linarith
  have htpos : 0 < t := by linarith
  have hw : 0 ≤ 1/t := by positivity
  have hw1 : 1/t ≤ 1 := (div_le_one htpos).mpr ht1
  have hdiff : -1 ≤ p.target-a ∧ p.target-a ≤ 1 := by constructor <;> linarith [htarget.1, htarget.2, ha.1, ha.2]
  exact blend_bounds (1/t) d.hbar (p.target-a) (-1) 1 hw hw1 hd hdiff

/-- Caller must bind these identifiers to actual model, data and source bytes.
This checks equality of fields; it does not authenticate bytes. -/
structure Identity where
  model : String
  modelRevision : String
  dataRevision : String
  parameterOrder : List String
  algorithm : String
  backend : String
  precision : Nat
  run : Nat
  chain : Nat
  source : String
  deriving DecidableEq, Repr, ToJson, FromJson

def Identity.valid (i : Identity) (p : Plan) : Bool :=
  i.model != "" && i.modelRevision != "" && i.dataRevision != "" &&
  i.algorithm != "" && i.backend != "" && i.precision > 0 && i.source != "" &&
  i.parameterOrder.length == p.dim && i.parameterOrder.Nodup

structure Address where
  run : Nat
  chain : Nat
  source : String
  transition : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

def Identity.address (i : Identity) (t : Nat) : Address := ⟨i.run,i.chain,i.source,t⟩

structure Observation where
  address : Address
  position : List ℚ
  accept : ℚ
  deriving DecidableEq, Repr, ToJson, FromJson

structure State where
  cursor : Nat
  position : List ℚ
  dual : Dual
  moments : List Moments
  diagonal : List ℚ
  deriving DecidableEq, Repr, ToJson, FromJson

def windowCount (p : Plan) (cursor : Nat) : Nat :=
  (p.gains.take cursor).foldl (fun n g => if g.closeWindow then 0 else n+1) 0

def State.valid (p : Plan) (s : State) : Bool :=
  s.position.length == p.dim && s.diagonal.length == p.dim &&
  s.moments.length == p.dim && s.dual.iter == min s.cursor p.gains.length &&
  decide (-1 ≤ s.dual.hbar ∧ s.dual.hbar ≤ 1) &&
  (s.dual.iter != 0 || (s.dual == ⟨0,0,p.initialLog,p.initialLog⟩ && s.diagonal == p.initialDiagonal)) &&
  s.diagonal.all (fun v => decide (p.floor ≤ v)) &&
  s.moments.all (fun m => m.n == windowCount p s.cursor && decide (0 ≤ m.m2) &&
    (m.n != 0 || m == Moments.empty) && (m.n != 1 || m.m2 == 0))

def initial (p : Plan) (pos : List ℚ) : State :=
  ⟨0,pos,⟨0,0,p.initialLog,p.initialLog⟩,List.replicate p.dim Moments.empty,p.initialDiagonal⟩

def start (i : Identity) (p : Plan) (pos : List ℚ) : Option State :=
  let s := initial p pos
  if p.valid && i.valid p && s.valid p then some s else none

def effectiveLog (p : Plan) (s : State) : ℚ :=
  if s.cursor < p.gains.length then s.dual.logStep else s.dual.average

/-- Observation is an externally supplied reference transition result.
This module does not claim to implement that sampler or its probability law. -/
def candidate (p : Plan) (s : State) (o : Observation) : State :=
  let next := {s with cursor := s.cursor+1, position := o.position}
  match p.gains[s.cursor]? with
  | none => next
  | some g =>
    let ms := List.zipWith Moments.push s.moments o.position
    let d := s.dual.push p g o.accept
    if g.closeWindow then
      {next with dual := d, moments := List.replicate p.dim Moments.empty,
                 diagonal := List.zipWith (fun m f => m.variance f p.floor) ms s.diagonal}
    else {next with dual := d, moments := ms}

/-- Missing observation is unresolved, not rejection. No logical advance
until a checked candidate is returned. -/
def step (i : Identity) (p : Plan) (s : State) (obs : Option Observation) : Option State :=
  match obs with
  | none => none
  | some o =>
    if !(p.valid && i.valid p && s.valid p && o.address == i.address s.cursor &&
        o.position.length == p.dim && decide (0 ≤ o.accept ∧ o.accept ≤ 1)) then none else
      let next := candidate p s o
      if next.valid p then some next else none

theorem step_unresolved (i : Identity) (p : Plan) (s : State) : step i p s none = none := rfl

theorem step_wrong_address (i : Identity) (p : Plan) (s : State) (o : Observation)
    (h : o.address ≠ i.address s.cursor) : step i p s (some o) = none := by
  simp [step, h]

theorem step_valid (i : Identity) (p : Plan) (s : State) (o : Option Observation) (r : State)
    (h : step i p s o = some r) : r.valid p = true := by
  cases o with
  | none => simp [step] at h
  | some o =>
    simp only [step] at h
    split at h
    · contradiction
    · split at h
      · cases h; assumption
      · contradiction

theorem candidate_cursor (p : Plan) (s : State) (o : Observation) :
    (candidate p s o).cursor = s.cursor+1 := by
  unfold candidate
  split
  · rfl
  · split <;> rfl

theorem step_cursor (i : Identity) (p : Plan) (s : State) (o : Option Observation) (r : State)
    (h : step i p s o = some r) : r.cursor = s.cursor+1 := by
  cases o with
  | none => simp [step] at h
  | some o =>
    simp only [step] at h
    split at h
    · contradiction
    · split at h
      · cases h; exact candidate_cursor p s o
      · contradiction

theorem candidate_production_frozen (p : Plan) (s : State) (o : Observation)
    (h : p.gains.length ≤ s.cursor) :
    (candidate p s o).dual = s.dual ∧ (candidate p s o).diagonal = s.diagonal ∧
    (candidate p s o).moments = s.moments := by
  simp [candidate, List.getElem?_eq_none h]

theorem step_production_frozen (i : Identity) (p : Plan) (s : State) (o : Option Observation)
    (r : State) (h : p.gains.length ≤ s.cursor) (hs : step i p s o = some r) :
    r.dual = s.dual ∧ r.diagonal = s.diagonal ∧ r.moments = s.moments := by
  cases o with
  | none => simp [step] at hs
  | some o =>
    simp only [step] at hs
    split at hs
    · contradiction
    · split at hs
      · cases hs; exact candidate_production_frozen p s o h
      · contradiction

def run (i : Identity) (p : Plan) (s : State) : List (Option Observation) → Option State
  | [] => some s
  | o :: os => (step i p s o).bind (fun r => run i p r os)

theorem run_append (i : Identity) (p : Plan) (s : State) (xs ys : List (Option Observation)) :
    run i p s (xs ++ ys) = (run i p s xs).bind (fun r => run i p r ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    cases step i p s x with
    | none => rfl
    | some r => exact ih r

theorem run_failed_prefix (i : Identity) (p : Plan) (s : State) (xs ys : List (Option Observation))
    (h : run i p s xs = none) : run i p s (xs ++ ys) = none := by
  rw [run_append, h]; rfl

theorem run_success_cursor (i : Identity) (p : Plan) (s r : State) (xs : List (Option Observation))
    (h : run i p s xs = some r) : r.cursor = s.cursor + xs.length := by
  induction xs generalizing s with
  | nil => simp [run] at h; simp [← h]
  | cons x xs ih =>
    simp only [run] at h
    cases hs : step i p s x with
    | none => simp [hs] at h
    | some mid =>
      have hr : run i p mid xs = some r := by simpa [hs] using h
      rw [ih mid hr, step_cursor i p s x mid hs]
      simp [Nat.add_comm, Nat.add_left_comm]

structure Checkpoint where
  version : Nat
  identity : Identity
  plan : Plan
  state : State
  deriving DecidableEq, Repr, ToJson, FromJson

def save (i : Identity) (p : Plan) (s : State) : Checkpoint := ⟨1,i,p,s⟩

def restore (i : Identity) (p : Plan) (c : Checkpoint) : Option State :=
  if c.version == 1 && c.identity == i && c.plan == p && p.valid && i.valid p && c.state.valid p
  then some c.state else none

theorem restore_saved (i : Identity) (p : Plan) (s : State)
    (hp : p.valid = true) (hi : i.valid p = true) (hs : s.valid p = true) :
    restore i p (save i p s) = some s := by simp [restore, save, hp, hi, hs]

theorem restore_identity_mismatch (i : Identity) (p : Plan) (c : Checkpoint)
    (h : c.identity ≠ i) : restore i p c = none := by simp [restore, h]

theorem restore_plan_mismatch (i : Identity) (p : Plan) (c : Checkpoint)
    (h : c.plan ≠ p) : restore i p c = none := by simp [restore, h]

theorem restore_version_mismatch (i : Identity) (p : Plan) (c : Checkpoint)
    (h : c.version ≠ 1) : restore i p c = none := by simp [restore, h]

/-- Canonical JSON only. Reject any bytes that do not exactly re-encode,
including extra fields, duplicate keys and trailing data. Not authentication. -/
def encode (c : Checkpoint) : String := (toJson c).compress

def decode (text : String) : Option Checkpoint := do
  let j ← (Json.parse text).toOption
  let c ← (fromJson? j : Except String Checkpoint).toOption
  if encode c == text then some c else none

def restoreText (i : Identity) (p : Plan) (text : String) : Option State :=
  (decode text).bind (restore i p)

theorem restore_resume (i : Identity) (p : Plan) (s mid : State)
    (xs ys : List (Option Observation)) (hp : p.valid = true) (hi : i.valid p = true)
    (hm : mid.valid p = true) (hr : run i p s xs = some mid) :
    run i p s (xs ++ ys) = (restore i p (save i p mid)).bind (fun r => run i p r ys) := by
  rw [run_append, hr, restore_saved i p mid hp hi hm]

/-! Additional all-input algebraic and replay consequences. -/

theorem moments_batch_count (xs : List ℚ) : (moments xs).n = xs.length := by
  simp [moments, moments_fold_count, Moments.empty]

theorem moments_batch_sum (xs : List ℚ) : (moments xs).sum = xs.sum := by
  rw [moments, moments_fold_sum]
  simp [Moments.sum, Moments.empty]

theorem moments_batch_squares (xs : List ℚ) :
    (moments xs).sumSquares = (xs.map (fun x => x^2)).sum := by
  rw [moments, moments_fold_squares]
  simp [Moments.sumSquares, Moments.empty]

/-- The online mean equals the ordinary batch mean for every nonempty tape. -/
theorem moments_batch_mean (xs : List ℚ) (h : xs ≠ []) :
    (moments xs).mean = xs.sum / (xs.length : ℚ) := by
  have hn : (xs.length : ℚ) ≠ 0 := by
    cases xs with
    | nil => exact False.elim (h rfl)
    | cons x xs => simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; positivity
  have he := moments_batch_sum xs
  rw [Moments.sum, moments_batch_count] at he
  apply (eq_div_iff hn).mpr
  simpa [mul_comm] using he

/-- The stored centered sum is the raw sum of squares less n times mean². -/
theorem moments_batch_m2 (xs : List ℚ) :
    (moments xs).m2 = (xs.map (fun x => x^2)).sum -
      (xs.length : ℚ) * (moments xs).mean^2 := by
  have he := moments_batch_squares xs
  rw [Moments.sumSquares, moments_batch_count] at he
  linarith

/-- Multiplication by the dual-averaging denominator telescopes exactly. -/
theorem dual_discrepancy_step (p : Plan) (g : Gain) (d : Dual) (a : ℚ)
    (ht : 0 < p.t0) :
    (((d.push p g a).iter : ℚ) + p.t0) * (d.push p g a).hbar =
      ((d.iter : ℚ) + p.t0) * d.hbar + (p.target-a) := by
  simp only [Dual.push, blend, Nat.cast_add, Nat.cast_one]
  have h : (d.iter : ℚ) + 1 + p.t0 ≠ 0 := by positivity
  field_simp
  ring

/-- Independent closed-form discrepancy for any finite admitted gain tape. -/
theorem dual_discrepancy_fold (p : Plan) (d : Dual) (xs : List (Gain × ℚ))
    (ht : 0 < p.t0) :
    let r := xs.foldl (fun st ga => st.push p ga.1 ga.2) d
    ((r.iter : ℚ) + p.t0) * r.hbar =
      ((d.iter : ℚ) + p.t0) * d.hbar + (xs.map (fun ga => p.target-ga.2)).sum := by
  induction xs generalizing d with
  | nil => simp
  | cons ga xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (d.push p ga.1 ga.2), dual_discrepancy_step p ga.1 d ga.2 ht]
    ring

theorem address_injective (i : Identity) : Function.Injective i.address := by
  intro a b h
  exact congrArg Address.transition h

theorem start_sound (i : Identity) (p : Plan) (pos : List ℚ) (s : State)
    (h : start i p pos = some s) :
    p.valid = true ∧ i.valid p = true ∧ s.valid p = true ∧ s = initial p pos := by
  dsimp only [start] at h
  split at h
  · rename_i hcheck
    cases h
    simpa [Bool.and_eq_true, and_assoc] using hcheck
  · contradiction

theorem restore_sound (i : Identity) (p : Plan) (c : Checkpoint) (s : State)
    (h : restore i p c = some s) :
    c.version = 1 ∧ c.identity = i ∧ c.plan = p ∧ p.valid = true ∧
      i.valid p = true ∧ s.valid p = true ∧ s = c.state := by
  unfold restore at h
  split at h
  · rename_i hcheck
    cases h
    simpa [Bool.and_eq_true, and_assoc] using hcheck
  · contradiction

/-- The canonical-text check proves that a successfully decoded value really
re-encodes to the exact input, independently of parser completeness. -/
theorem decode_sound (text : String) (c : Checkpoint)
    (h : decode text = some c) : encode c = text := by
  change ((Json.parse text).toOption.bind (fun j =>
    (fromJson? j : Except String Checkpoint).toOption.bind (fun cp =>
      if encode cp == text then some cp else none))) = some c at h
  cases hj : (Json.parse text).toOption with
  | none => simp [hj] at h
  | some j =>
    rw [hj, Option.bind_some] at h
    cases hc : (fromJson? j : Except String Checkpoint).toOption with
    | none => simp [hc] at h
    | some cp =>
      rw [hc, Option.bind_some] at h
      split at h
      · rename_i he
        cases h
        simpa using he
      · contradiction

theorem run_valid (i : Identity) (p : Plan) (s r : State) (xs : List (Option Observation))
    (hs : s.valid p = true) (hr : run i p s xs = some r) : r.valid p = true := by
  induction xs generalizing s with
  | nil => simp [run] at hr; simpa [← hr] using hs
  | cons x xs ih =>
    simp only [run] at hr
    cases h : step i p s x with
    | none => simp [h] at hr
    | some mid =>
      exact ih mid (step_valid i p s x mid h) (by simpa [h] using hr)

/-- Production freezes the complete adaptation state across arbitrary finite
runs, not only across one successful observation. -/
theorem run_production_frozen (i : Identity) (p : Plan) (s r : State)
    (xs : List (Option Observation)) (h : p.gains.length ≤ s.cursor)
    (hr : run i p s xs = some r) :
    r.dual = s.dual ∧ r.diagonal = s.diagonal ∧ r.moments = s.moments ∧
      effectiveLog p r = effectiveLog p s := by
  induction xs generalizing s with
  | nil => simp [run] at hr; subst r; simp
  | cons x xs ih =>
    simp only [run] at hr
    cases hstep : step i p s x with
    | none => simp [hstep] at hr
    | some mid =>
      have hc := step_cursor i p s x mid hstep
      have hm : p.gains.length ≤ mid.cursor := by omega
      have hf := step_production_frozen i p s x mid h hstep
      have hnext := ih mid hm (by simpa [hstep] using hr)
      have he : effectiveLog p mid = effectiveLog p s := by
        simp [effectiveLog, Nat.not_lt.mpr h, Nat.not_lt.mpr hm, hf.1]
      exact ⟨hnext.1.trans hf.1, hnext.2.1.trans hf.2.1,
        hnext.2.2.1.trans hf.2.2, hnext.2.2.2.trans he⟩

end AxiomInfer.WarmupReference

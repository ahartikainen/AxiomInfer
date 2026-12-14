import AxiomInfer.Numerics.NativeContract
import AxiomInfer.SMC.NumericalResampling

set_option autoImplicit false
namespace AxiomInfer.NativeReference
open AxiomInfer.Numerics AxiomInfer.Execution AxiomInfer.Probability AxiomInfer.SMC

/-- Semantic models of Rust's checked integer operations. These theorems
prove the word/reference boundary, not the extracted Rust implementation. -/
def add64 (a b : Int64) := narrow64 (a.toInt+b.toInt)
def sub64 (a b : Int64) := narrow64 (a.toInt-b.toInt)
def mul64 (a b : Int64) := narrow64 (a.toInt*b.toInt)

theorem add64_some (a b c : Int64) (h : add64 a b = some c) :
    c.toInt = a.toInt+b.toInt := narrow64_some _ _ h

theorem add64_none (a b : Int64) : add64 a b = none ↔ ¬ fits64 (a.toInt+b.toInt) :=
  narrow64_none _

theorem sub64_refines (a b : Int64) : sub64 a b = checkedSub64 a b :=
  (checked_sub64_exact a b).symm

theorem sub64_some (a b c : Int64) (h : sub64 a b = some c) :
    c.toInt = a.toInt-b.toInt := narrow64_some _ _ h

theorem sub64_none (a b : Int64) : sub64 a b = none ↔ ¬ fits64 (a.toInt-b.toInt) :=
  narrow64_none _

theorem mul64_some (a b c : Int64) (h : mul64 a b = some c) :
    c.toInt = a.toInt*b.toInt := narrow64_some _ _ h

theorem mul64_none (a b : Int64) : mul64 a b = none ↔ ¬ fits64 (a.toInt*b.toInt) :=
  narrow64_none _

/-- Raw input validation, unlike the proof-carrying Grid64 interface. -/
def grid (lo hi : Int64) : Option Grid64 :=
  if h : lo ≤ hi then some ⟨lo,hi,h⟩ else none

theorem grid_none (lo hi : Int64) : grid lo hi = none ↔ hi < lo := by
  unfold grid
  split <;> simp_all

inductive MhResult where
  | invalidInterval | overflow | accept | reject | ambiguous
  deriving DecidableEq, Repr

def decisionResult : Decision → MhResult
  | .accept => .accept | .reject => .reject | .ambiguous => .ambiguous

def mhChecked (u a b : Grid64) : MhResult :=
  ((mh64 u a b).map decisionResult).getD .overflow

def mhRaw (u a b : Int64 × Int64) : MhResult :=
  match grid u.1 u.2, grid a.1 a.2, grid b.1 b.2 with
  | some u, some a, some b => mhChecked u a b
  | _, _, _ => .invalidInterval

theorem mh_raw_valid (u a b : Grid64) :
    mhRaw (u.lo,u.hi) (a.lo,a.hi) (b.lo,b.hi) = mhChecked u a b := by
  simp [mhRaw,grid,u.ordered,a.ordered,b.ordered]

theorem mh_checked_accept_iff (u a b : Grid64) :
    mhChecked u a b = .accept ↔ mh64 u a b = some .accept := by
  cases h : mh64 u a b with
  | none => simp [mhChecked,h]
  | some d => cases d <;> simp [mhChecked,h,decisionResult]

theorem mh_checked_reject_iff (u a b : Grid64) :
    mhChecked u a b = .reject ↔ mh64 u a b = some .reject := by
  cases h : mh64 u a b with
  | none => simp [mhChecked,h]
  | some d => cases d <;> simp [mhChecked,h,decisionResult]

theorem mh_checked_ambiguous_iff (u a b : Grid64) :
    mhChecked u a b = .ambiguous ↔ mh64 u a b = some .ambiguous := by
  cases h : mh64 u a b with
  | none => simp [mhChecked,h]
  | some d => cases d <;> simp [mhChecked,h,decisionResult]

theorem mh_checked_overflow_iff (u a b : Grid64) :
    mhChecked u a b = .overflow ↔ mh64 u a b = none := by
  cases h : mh64 u a b with
  | none => simp [mhChecked,h]
  | some d => cases d <;> simp [mhChecked,h,decisionResult]

theorem mh_accept_reference (p : Nat) (u a b : Grid64) (logu old new : ℝ)
    (hu : Contains (gridEnclosure p (widen64 u)) logu)
    (ha : Contains (gridEnclosure p (widen64 a)) old)
    (hb : Contains (gridEnclosure p (widen64 b)) new)
    (h : mhChecked u a b = .accept) : logu ≤ min 0 (old-new) :=
  mh64_accept_sound p u a b logu old new hu ha hb ((mh_checked_accept_iff u a b).mp h)

theorem mh_reject_reference (p : Nat) (u a b : Grid64) (logu old new : ℝ)
    (hu : Contains (gridEnclosure p (widen64 u)) logu)
    (ha : Contains (gridEnclosure p (widen64 a)) old)
    (hb : Contains (gridEnclosure p (widen64 b)) new)
    (h : mhChecked u a b = .reject) : min 0 (old-new) < logu :=
  mh64_reject_sound p u a b logu old new hu ha hb ((mh_checked_reject_iff u a b).mp h)

/-- Machine-word subtraction scan; the guard excludes wraparound. -/
def selectWord : List UInt64 → UInt64 → Option Nat
  | [], _ => none
  | w::ws,r => if r < w then some 0 else (selectWord ws (r-w)).map Nat.succ

theorem select_word_refines (ws : List UInt64) (r : UInt64) :
    selectWord ws r = selectRank (ws.map UInt64.toNat) r.toNat := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : r.toNat < w.toNat
    · have h' : r < w := UInt64.lt_iff_toNat_lt.mpr h
      simp [selectWord,selectRank,h,h']
    · have h' : ¬ r < w := fun hh => h (UInt64.lt_iff_toNat_lt.mp hh)
      have hw : w ≤ r := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt h)
      simp [selectWord,selectRank,h,h',ih,UInt64.toNat_sub_of_le r w hw]

theorem select_word_none (ws : List UInt64) (r : UInt64) :
    selectWord ws r = none ↔ (ws.map UInt64.toNat).sum ≤ r.toNat := by
  rw [select_word_refines,select_rank_none]

theorem select_word_interval (ws : List UInt64) (r : UInt64) (i : Nat) :
    selectWord ws r = some i ↔ i < ws.length ∧
      prefixWeight (ws.map UInt64.toNat) i ≤ r.toNat ∧
      r.toNat < prefixWeight (ws.map UInt64.toNat) i + weightAt (ws.map UInt64.toNat) i := by
  rw [select_word_refines,select_rank_interval,List.length_map]

inductive RankResult where
  | invalidBound | retry | rank (r : Nat)
  deriving DecidableEq, Repr

def rankWord (bound : Nat) (word : UInt64) : RankResult :=
  if bound = 0 ∨ 2^64 < bound then .invalidBound else
    match boundedRank64 bound word with
    | none => .retry
    | some r => .rank r

theorem rank_invalid_iff (b : Nat) (w : UInt64) :
    rankWord b w = .invalidBound ↔ b = 0 ∨ 2^64 < b := by
  unfold rankWord
  split
  · simp_all
  · cases boundedRank64 b w <;> simp_all

theorem rank_word_refines (b : Nat) (w : UInt64) (r : Nat) :
    rankWord b w = .rank r ↔ (0 < b ∧ b ≤ 2^64) ∧ boundedRank64 b w = some r := by
  unfold rankWord
  split
  · rename_i h
    constructor
    · intro h'; contradiction
    · rintro ⟨hb,_⟩; omega
  · rename_i h
    have hb : 0 < b ∧ b ≤ 2^64 := by omega
    rw [show (0 < b ∧ b ≤ 2^64) = True from propext (iff_true_intro hb),true_and]
    cases boundedRank64 b w <;> simp

theorem rank_retry_iff (b : Nat) (w : UInt64) :
    rankWord b w = .retry ↔ (0 < b ∧ b ≤ 2^64) ∧ 2^64 / b * b ≤ w.toNat := by
  unfold rankWord
  split
  · rename_i h
    constructor
    · intro h'; contradiction
    · rintro ⟨hb,_⟩; omega
  · rename_i h
    have hb : 0 < b ∧ b ≤ 2^64 := by omega
    have he : boundedRank64 b w = none ↔ 2^64 / b * b ≤ w.toNat := by
      simp [boundedRank64,bounded_rank_none,hb.1,not_lt]
    rw [← he,show (0 < b ∧ b ≤ 2^64) = True from propext (iff_true_intro hb),true_and]
    cases boundedRank64 b w <;> simp

theorem rank_word_bounded (b : Nat) (w : UInt64) (r : Nat)
    (h : rankWord b w = .rank r) : r < b ∧ r = w.toNat % b :=
  bounded_rank64_sound b w r ((rank_word_refines b w r).mp h).2

theorem rank_full_word (w : UInt64) : rankWord (2^64) w = .rank w.toNat := by
  apply (rank_word_refines _ _ _).mpr
  refine ⟨by decide,?_⟩
  have h := w.toNat_lt
  simp [boundedRank64,boundedRank,Nat.mod_eq_of_lt h,h]

/-- Typed address layout matches the four-word Rust encoding. -/
structure Address64 where
  run : UInt64
  chain : UInt32
  transition : UInt64
  purpose : UInt32
  draw : UInt64
  deriving DecidableEq, Repr

structure Counter64 where
  run : UInt64
  chainPurpose : UInt64
  transition : UInt64
  draw : UInt64
  deriving DecidableEq, Repr

def pack32 (a b : UInt32) : UInt64 := UInt64.ofNat (a.toNat * 2^32 + b.toNat)

theorem pack32_value (a b : UInt32) :
    (pack32 a b).toNat = a.toNat * 2^32 + b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h : a.toNat * 2^32 + b.toNat < 2^64 := by omega
  rw [pack32,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]

def encode (a : Address64) : Counter64 := ⟨a.run,pack32 a.chain a.purpose,a.transition,a.draw⟩

def decode (c : Counter64) : Address64 :=
  ⟨c.run,UInt32.ofNat (c.chainPurpose.toNat / 2^32),c.transition,
    UInt32.ofNat (c.chainPurpose.toNat % 2^32),c.draw⟩

theorem decode_encode (a : Address64) : decode (encode a) = a := by
  cases a with
  | mk run chain transition purpose draw =>
    have hp := purpose.toNat_lt
    have hc := chain.toNat_lt
    simp only [decode,encode,pack32_value]
    congr 1
    · apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat',Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hp,Nat.zero_add,Nat.mod_eq_of_lt hc]
    · apply UInt32.toNat_inj.mp
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hp,UInt32.toNat_ofNat',Nat.mod_eq_of_lt hp]

theorem encode_injective : Function.Injective encode := by
  intro a b h
  have e := congrArg decode h
  simpa only [decode_encode] using e

/-- The guarded u128 cutoff and cast used by the native finite-word mapper. -/
theorem rank_cutoff_capacity (b : Nat) : 2^64 / b * b ≤ 2^64 :=
  Nat.div_mul_le_self _ _

theorem rank_word_capacity (b : Nat) (w : UInt64) (r : Nat)
    (h : rankWord b w = .rank r) : r < 2^64 := by
  rw [(rank_word_bounded b w r h).2]
  exact lt_of_le_of_lt (Nat.mod_le _ _) w.toNat_lt

theorem rank_word_count (b r : Nat) (hb : 0 < b ∧ b ≤ 2^64) (hr : r < b) :
    ((Finset.range (2^64)).filter (fun w => rankWord b (UInt64.ofNat w) = .rank r)).card = 2^64/b := by
  have he : (Finset.range (2^64)).filter (fun w => rankWord b (UInt64.ofNat w) = .rank r) =
      (Finset.range (2^64)).filter (fun w => boundedRank (2^64) b w = some r) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hw,h⟩
      refine ⟨hw,?_⟩
      have hn := ((rank_word_refines b (UInt64.ofNat w) r).mp h).2
      rwa [boundedRank64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hw] at hn
    · rintro ⟨hw,h⟩
      exact ⟨hw,(rank_word_refines b (UInt64.ofNat w) r).mpr ⟨hb,by
        rwa [boundedRank64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hw]⟩⟩
  rw [he,bounded_rank_count _ _ _ hb.1 hr]

theorem pack_pair_exact (radix high low : Nat) (word : UInt64) :
    packPair radix high low = some word ↔
      low < radix ∧ high*radix+low < 2^64 ∧ word.toNat = high*radix+low := by
  constructor
  · intro h
    obtain ⟨hl,hw⟩ := pack_pair_value radix high low word h
    exact ⟨hl,by rw [← hw]; exact word.toNat_lt,hw⟩
  · rintro ⟨hl,hf,hw⟩
    unfold packPair
    rw [ite_eq_left ⟨hl,hf⟩]
    congr 1
    exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hf,hw])

theorem pack_pair_failure (radix high low : Nat) :
    packPair radix high low = none ↔ radix ≤ low ∨ 2^64 ≤ high*radix+low := by
  unfold packPair
  split
  · rename_i h; have hn : ¬ (radix ≤ low ∨ 2^64 ≤ high*radix+low) := by omega
    exact iff_of_false (by simp) hn
  · rename_i h; have hn : radix ≤ low ∨ 2^64 ≤ high*radix+low := by omega
    exact iff_of_true rfl hn

inductive ResampleResult where
  | zeroTotal | weightOverflow | retry | ancestor (i : Nat) | inconsistent
  deriving DecidableEq, Repr

/-- The bounded native sum has the same mathematical total on success.
Early termination above capacity is safe because all weights are unsigned. -/
def totalWeight (ws : List UInt64) : Nat := (ws.map UInt64.toNat).sum

def resampleOne (ws : List UInt64) (word : UInt64) : ResampleResult :=
  if totalWeight ws = 0 then .zeroTotal else
  if 2^64 < totalWeight ws then .weightOverflow else
  match rankWord (totalWeight ws) word with
  | .retry => .retry
  | .invalidBound => .inconsistent
  | .rank r => match selectWord ws (UInt64.ofNat r) with
    | none => .inconsistent
    | some i => .ancestor i

theorem resample_zero_iff (ws : List UInt64) (w : UInt64) :
    resampleOne ws w = .zeroTotal ↔ totalWeight ws = 0 := by
  unfold resampleOne
  split
  · simp_all
  · split
    · simp_all
    · cases rankWord (totalWeight ws) w with
      | invalidBound => simp_all
      | retry => simp_all
      | rank r => cases hsel : selectWord ws (UInt64.ofNat r) <;> simp_all

theorem resample_overflow_iff (ws : List UInt64) (w : UInt64) :
    resampleOne ws w = .weightOverflow ↔ 2^64 < totalWeight ws := by
  unfold resampleOne
  split
  · simp_all
  · split
    · simp_all
    · cases rankWord (totalWeight ws) w with
      | invalidBound => simp_all
      | retry => simp_all
      | rank r => cases hsel : selectWord ws (UInt64.ofNat r) <;> simp_all

theorem resample_one_refines (ws : List UInt64) (w : UInt64) (i : Nat)
    (hb : 0 < totalWeight ws ∧ totalWeight ws ≤ 2^64) :
    resampleOne ws w = .ancestor i ↔ resampleWord (2^64) (ws.map UInt64.toNat) w.toNat = some i := by
  unfold resampleOne
  rw [ite_eq_right (Nat.ne_of_gt hb.1),ite_eq_right (Nat.not_lt.mpr hb.2)]
  cases hr : rankWord (totalWeight ws) w with
  | invalidBound =>
    have he := (rank_invalid_iff _ _).mp hr
    omega
  | retry =>
    have he := (rank_retry_iff _ _).mp hr
    have hn : boundedRank (2^64) (totalWeight ws) w.toNat = none :=
      (bounded_rank_none _ _ _).mpr (by omega)
    unfold resampleWord
    rw [← totalWeight,hn]
    simp
  | rank r =>
    have he := ((rank_word_refines _ _ _).mp hr).2
    change boundedRank (2^64) (totalWeight ws) w.toNat = some r at he
    have hc := rank_word_capacity _ _ _ hr
    simp only [select_word_refines,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hc]
    unfold resampleWord
    rw [← totalWeight,he]
    cases hsel : selectRank (ws.map UInt64.toNat) r <;> simp [hsel]

theorem resample_ancestor_sound (ws : List UInt64) (w : UInt64) (i : Nat)
    (h : resampleOne ws w = .ancestor i) : i < ws.length ∧ 0 < weightAt (ws.map UInt64.toNat) i := by
  have hb : 0 < totalWeight ws ∧ totalWeight ws ≤ 2^64 := by
    constructor
    · by_contra hn
      have hz : totalWeight ws = 0 := by omega
      have he := (resample_zero_iff ws w).mpr hz
      rw [h] at he; contradiction
    · by_contra hn
      have he := (resample_overflow_iff ws w).mpr (by omega)
      rw [h] at he; contradiction
  have hh := resample_word_sound _ _ _ _ ((resample_one_refines ws w i hb).mp h)
  simpa only [List.length_map] using hh

theorem resample_ancestor_count (ws : List UInt64) (i : Nat)
    (hb : 0 < totalWeight ws ∧ totalWeight ws ≤ 2^64) (hi : i < ws.length) :
    ((Finset.range (2^64)).filter (fun w => resampleOne ws (UInt64.ofNat w) = .ancestor i)).card =
      weightAt (ws.map UInt64.toNat) i * (2^64/totalWeight ws) := by
  have he : (Finset.range (2^64)).filter (fun w => resampleOne ws (UInt64.ofNat w) = .ancestor i) =
      (Finset.range (2^64)).filter (fun w => resampleWord (2^64) (ws.map UInt64.toNat) w = some i) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hw,h⟩
      have hh := (resample_one_refines ws (UInt64.ofNat w) i hb).mp h
      rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hw] at hh
      exact ⟨hw,hh⟩
    · rintro ⟨hw,h⟩
      exact ⟨hw,(resample_one_refines ws (UInt64.ofNat w) i hb).mpr (by rwa [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hw])⟩
  rw [he]
  exact resample_word_count _ _ _ hb.1 (by simpa only [List.length_map] using hi)


/-- The actual serial accumulator can stop early, since remaining weights
are nonnegative. The semantic bound covers even the full 2^64 capacity. -/
def accumulate (cap acc : Nat) : List UInt64 → Option Nat
  | [] => if acc ≤ cap then some acc else none
  | w::ws => if cap < acc+w.toNat then none else accumulate cap (acc+w.toNat) ws

theorem accumulate_exact (cap acc : Nat) (ws : List UInt64) :
    accumulate cap acc ws =
      if acc+totalWeight ws ≤ cap then some (acc+totalWeight ws) else none := by
  induction ws generalizing acc with
  | nil => simp [accumulate,totalWeight]
  | cons w ws ih =>
    have he : totalWeight (w::ws) = w.toNat+totalWeight ws := rfl
    rw [accumulate,he]
    split
    · rename_i h
      have hn : ¬ acc + (w.toNat + totalWeight ws) ≤ cap := by omega
      rw [ite_eq_right hn]
    · rw [ih,Nat.add_assoc]

theorem accumulate_intermediate_fits (acc : Nat) (w : UInt64) (h : acc ≤ 2^64) :
    acc+w.toNat < 2^65 := by
  have hw := w.toNat_lt
  omega

theorem resample_no_inconsistent (ws : List UInt64) (w : UInt64) :
    resampleOne ws w ≠ .inconsistent := by
  unfold resampleOne
  split
  · simp
  · rename_i hz
    split
    · simp
    · rename_i hcap
      cases hr : rankWord (totalWeight ws) w with
      | invalidBound =>
        have he := (rank_invalid_iff _ _).mp hr
        omega
      | retry => simp
      | rank r =>
        have hs := rank_word_bounded _ _ _ hr
        have hc := rank_word_capacity _ _ _ hr
        have he : selectWord ws (UInt64.ofNat r) ≠ none := by
          intro hn
          have hh := (select_word_none ws (UInt64.ofNat r)).mp hn
          rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hc] at hh
          change totalWeight ws ≤ r at hh
          omega
        cases hsel : selectWord ws (UInt64.ofNat r) with
        | none => exact False.elim (he hsel)
        | some i => simp [hsel]

theorem resample_retry_iff (ws : List UInt64) (w : UInt64) :
    resampleOne ws w = .retry ↔ (0 < totalWeight ws ∧ totalWeight ws ≤ 2^64) ∧
      2^64 / totalWeight ws * totalWeight ws ≤ w.toNat := by
  unfold resampleOne
  split
  · rename_i h
    constructor
    · intro h'; contradiction
    · rintro ⟨hb,_⟩; omega
  · rename_i hz
    split
    · rename_i h
      constructor
      · intro h'; contradiction
      · rintro ⟨hb,_⟩; omega
    · rw [← rank_retry_iff]
      cases hr : rankWord (totalWeight ws) w with
      | invalidBound => simp
      | retry => simp
      | rank r => cases hs : selectWord ws (UInt64.ofNat r) <;> simp [hs]

theorem pack_pair_intermediate_fits (radix high low : Nat) (h : high*radix+low < 2^64) :
    high*radix < 2^64 := by omega

theorem mh_raw_invalid_iff (u a b : Int64 × Int64) :
    mhRaw u a b = .invalidInterval ↔ u.2 < u.1 ∨ a.2 < a.1 ∨ b.2 < b.1 := by
  by_cases hu : u.1 ≤ u.2
  · by_cases ha : a.1 ≤ a.2
    · by_cases hb : b.1 ≤ b.2
      · have hnot : ¬ (u.2 < u.1 ∨ a.2 < a.1 ∨ b.2 < b.1) := by
          simp only [Int64.lt_iff_toInt_lt]
          rw [Int64.le_iff_toInt_le] at hu ha hb
          omega
        simp only [mhRaw,grid,dite_eq_left hu,dite_eq_left ha,dite_eq_left hb,mhChecked]
        apply iff_of_false _ hnot
        cases mh64 ⟨u.1,u.2,hu⟩ ⟨a.1,a.2,ha⟩ ⟨b.1,b.2,hb⟩ with
        | none => simp
        | some d => cases d <;> simp [decisionResult]
      · have hlt : b.2 < b.1 := by
          rw [Int64.lt_iff_toInt_lt]
          rw [Int64.le_iff_toInt_le] at hb
          omega
        simp [mhRaw,grid,hu,ha,hb,hlt]
    · have hlt : a.2 < a.1 := by
        rw [Int64.lt_iff_toInt_lt]
        rw [Int64.le_iff_toInt_le] at ha
        omega
      simp [mhRaw,grid,hu,ha,hlt]
  · have hlt : u.2 < u.1 := by
      rw [Int64.lt_iff_toInt_lt]
      rw [Int64.le_iff_toInt_le] at hu
      omega
    simp [mhRaw,grid,hu,hlt]

/-- Semantics of the restricted checked-arithmetic MIR template. The
separate host checker accepts only the entire known control-flow body.
Compiler correctness and the interpretation of Rust MIR are trust boundaries. -/
inductive CheckedOp where
  | add | sub | mul
  deriving DecidableEq, Repr

def evalInt (op : CheckedOp) (a b : Int64) : Int :=
  match op with
  | .add => a.toInt+b.toInt
  | .sub => a.toInt-b.toInt
  | .mul => a.toInt*b.toInt

def evalWrapped (op : CheckedOp) (a b : Int64) : Int64 :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b

def overflowPair (op : CheckedOp) (a b : Int64) : Int64 × Bool :=
  (evalWrapped op a b,decide (¬ fits64 (evalInt op a b)))

def mirChecked (op : CheckedOp) (a b : Int64) : Option Int64 :=
  let p := overflowPair op a b
  if p.2 then none else some p.1

theorem eval_wrapped_exact (op : CheckedOp) (a b : Int64) (h : fits64 (evalInt op a b)) :
    (evalWrapped op a b).toInt = evalInt op a b := by
  cases op with
  | add =>
    change fits64 (a.toInt+b.toInt) at h
    change (a+b).toInt = a.toInt+b.toInt
    rw [Int64.toInt_add]
    exact Int.bmod_eq_of_le h.1 h.2
  | sub =>
    change fits64 (a.toInt-b.toInt) at h
    change (a-b).toInt = a.toInt-b.toInt
    rw [Int64.toInt_sub]
    exact Int.bmod_eq_of_le h.1 h.2
  | mul =>
    change fits64 (a.toInt*b.toInt) at h
    change (a*b).toInt = a.toInt*b.toInt
    rw [Int64.toInt_mul]
    exact Int.bmod_eq_of_le h.1 h.2

theorem mir_checked_refines (op : CheckedOp) (a b : Int64) :
    mirChecked op a b = narrow64 (evalInt op a b) := by
  by_cases h : fits64 (evalInt op a b)
  · simp only [mirChecked,overflowPair,h,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,
      narrow64]
    congr 1
    exact Int64.toInt_inj.mp (by rw [eval_wrapped_exact op a b h,Int64.toInt_ofInt_of_le h.1 h.2])
  · simp [mirChecked,overflowPair,narrow64,h]

theorem mir_add64_refines (a b : Int64) : mirChecked .add a b = add64 a b := mir_checked_refines _ _ _
theorem mir_sub64_refines (a b : Int64) : mirChecked .sub a b = sub64 a b := mir_checked_refines _ _ _
theorem mir_mul64_refines (a b : Int64) : mirChecked .mul a b = mul64 a b := mir_checked_refines _ _ _

end AxiomInfer.NativeReference

import AxiomInferNativeReference.Foundation

set_option autoImplicit false
namespace AxiomInfer.L4Campaign.Round95
open AxiomInfer.NativeReference AxiomInfer.Execution AxiomInfer.Numerics AxiomInfer.SMC AxiomInfer.Probability

/-! Models of the actual serial branch/loop order of the Round 93 Rust
functions. These are all-input semantic correspondences for the explicitly
written models. A verified Rust/MIR extraction and compiler correspondence
are separate obligations. -/

def narrowUnsigned (n : Nat) : Option UInt64 :=
  if n < 2^64 then some (UInt64.ofNat n) else none

theorem narrow_unsigned_some (n : Nat) (w : UInt64) :
    narrowUnsigned n = some w ↔ n < 2^64 ∧ w.toNat = n := by
  unfold narrowUnsigned
  split
  next h =>
    simp only [Option.some.injEq, h, true_and]
    constructor
    · intro he
      rw [← he, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    · intro hw
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, hw])
  next h =>
    exact iff_of_false (by simp) (fun he => h he.1)

theorem narrow_unsigned_none (n : Nat) : narrowUnsigned n = none ↔ 2^64 ≤ n := by
  unfold narrowUnsigned
  split <;> simp_all

def checkedMulU (a b : UInt64) : Option UInt64 := narrowUnsigned (a.toNat*b.toNat)
def checkedAddU (a b : UInt64) : Option UInt64 := narrowUnsigned (a.toNat+b.toNat)

/-- The guarded checked multiplication followed by checked addition, not
an unguarded machine expression. -/
def packLoop (radix high low : UInt64) : Option UInt64 :=
  if low.toNat ≥ radix.toNat then none
  else (checkedMulU high radix).bind (fun p => checkedAddU p low)

theorem pack_loop_refines (radix high low : UInt64) :
    packLoop radix high low = packPair radix.toNat high.toNat low.toNat := by
  unfold packLoop packPair
  by_cases hl : low.toNat < radix.toNat
  · have hn : ¬ low.toNat ≥ radix.toNat := by omega
    rw [ite_eq_right hn]
    unfold checkedMulU checkedAddU narrowUnsigned
    by_cases hm : high.toNat*radix.toNat < 2^64
    · rw [ite_eq_left hm]
      simp only [Option.bind_some, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm, hl, true_and]
    · rw [ite_eq_right hm]
      have hf : ¬ (low.toNat < radix.toNat ∧ high.toNat*radix.toNat+low.toNat < 2^64) := by omega
      rw [ite_eq_right hf]
      rfl
  · rw [ite_eq_left (by omega : low.toNat ≥ radix.toNat), ite_eq_right (fun h => hl h.1)]

theorem pack_loop_exact (radix high low word : UInt64) :
    packLoop radix high low = some word ↔ low.toNat < radix.toNat ∧
      high.toNat*radix.toNat+low.toNat < 2^64 ∧
      word.toNat = high.toNat*radix.toNat+low.toNat := by
  rw [pack_loop_refines,pack_pair_exact]

theorem pack_loop_failure (radix high low : UInt64) :
    packLoop radix high low = none ↔ radix.toNat ≤ low.toNat ∨
      2^64 ≤ high.toNat*radix.toNat+low.toNat := by
  rw [pack_loop_refines,pack_pair_failure]

/-- Native scan keeps an absolute index, whereas the old model increments
returned indices on unwinding. Prove the accumulator transformation. -/
def scanFrom (offset : Nat) (rank : UInt64) : List UInt64 → Option Nat
  | [] => none
  | w::ws => if rank < w then some offset else scanFrom (offset+1) (rank-w) ws

theorem scan_from_refines (ws : List UInt64) (offset : Nat) (r : UInt64) :
    scanFrom offset r ws = (selectWord ws r).map (fun i => offset+i) := by
  induction ws generalizing offset r with
  | nil => rfl
  | cons w ws ih =>
    unfold scanFrom selectWord
    split
    · simp
    · rw [ih]
      cases selectWord ws (r-w) with
      | none => rfl
      | some i => simp only [Option.map_some, Option.some.injEq]; omega

theorem scan_zero_refines (ws : List UInt64) (r : UInt64) :
    scanFrom 0 r ws = selectWord ws r := by
  rw [scan_from_refines]
  cases selectWord ws r <;> simp

theorem scan_from_range (ws : List UInt64) (offset : Nat) (r : UInt64) (i : Nat)
    (h : scanFrom offset r ws = some i) : offset ≤ i ∧ i < offset+ws.length := by
  induction ws generalizing offset r with
  | nil => simp [scanFrom] at h
  | cons w ws ih =>
    unfold scanFrom at h
    split at h
    · have he := Option.some.inj h
      simp only [List.length_cons]; omega
    · have he := ih (offset+1) (r-w) h
      simp only [List.length_cons]; omega

theorem scan_from_no_index_overflow (ws : List UInt64) (offset : Nat) (r : UInt64) (i : Nat)
    (hc : offset+ws.length ≤ 2^64) (h : scanFrom offset r ws = some i) : i < 2^64 := by
  have he := scan_from_range ws offset r i h
  omega

theorem scan_zero_none (ws : List UInt64) (r : UInt64) :
    scanFrom 0 r ws = none ↔ totalWeight ws ≤ r.toNat := by
  rw [scan_zero_refines,select_word_none,totalWeight]

/-- Actual Rust u128 arithmetic order, represented as exact Nat arithmetic.
The width bounds are proved below, not assumed for admitted operands. -/
def rankWide (bound : Nat) (word : UInt64) : RankResult :=
  if bound = 0 ∨ 2^64 < bound then .invalidBound
  else if 2^64/bound*bound ≤ word.toNat then .retry
  else .rank (word.toNat % bound)

theorem rank_wide_refines (b : Nat) (w : UInt64) : rankWide b w = rankWord b w := by
  by_cases hb : b = 0 ∨ 2^64 < b
  · rw [rankWide,rankWord,ite_eq_left hb,ite_eq_left hb]
  · have hp : 0 < b ∧ b ≤ 2^64 := by omega
    by_cases hc : 2^64/b*b ≤ w.toNat
    · rw [rankWide,ite_eq_right hb,ite_eq_left hc,(rank_retry_iff b w).mpr ⟨hp,hc⟩]
    · rw [rankWide,ite_eq_right hb,ite_eq_right hc]
      symm
      apply (rank_word_refines b w (w.toNat%b)).mpr
      refine ⟨hp,?_⟩
      unfold boundedRank64 boundedRank
      have hcut : w.toNat < 2^64 / b * b := by omega
      rw [ite_eq_left ⟨hp.1,hcut⟩]

theorem rank_wide_cutoff_fits (b : Nat) : 2^64/b*b < 2^128 := by
  have h := rank_cutoff_capacity b
  omega

theorem rank_wide_cast_exact (b : Nat) (w : UInt64) (r : Nat)
    (h : rankWide b w = .rank r) : (UInt64.ofNat r).toNat = r := by
  rw [rank_wide_refines] at h
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (rank_word_capacity b w r h)]

theorem rank_wide_divisor (b : Nat) (w : UInt64) (r : Nat)
    (h : rankWide b w = .rank r) : 0 < b ∧ b ≤ 2^64 := by
  rw [rank_wide_refines] at h
  exact ((rank_word_refines b w r).mp h).1

/-- The Rust loop checks the accumulated total after each nonnegative
weight, then calls the bounded-rank and subtraction-scan branches. -/
def resampleLoop (ws : List UInt64) (word : UInt64) : ResampleResult :=
  match accumulate (2^64) 0 ws with
  | none => .weightOverflow
  | some total =>
    if total = 0 then .zeroTotal else
    match rankWide total word with
    | .retry => .retry
    | .invalidBound => .inconsistent
    | .rank r => match scanFrom 0 (UInt64.ofNat r) ws with
      | none => .inconsistent
      | some i => .ancestor i

theorem resample_loop_refines (ws : List UInt64) (w : UInt64) :
    resampleLoop ws w = resampleOne ws w := by
  unfold resampleLoop resampleOne
  rw [accumulate_exact,Nat.zero_add]
  by_cases hc : totalWeight ws ≤ 2^64
  · have hn : ¬ 2^64 < totalWeight ws := by omega
    rw [ite_eq_left hc]
    by_cases hz : totalWeight ws = 0
    · simp [hz]
    · rw [ite_eq_right hz,ite_eq_right hn]
      simp only [ite_eq_right hz,rank_wide_refines,scan_zero_refines]
      rfl
  · have hz : totalWeight ws ≠ 0 := by omega
    have hh : 2^64 < totalWeight ws := by omega
    rw [ite_eq_right hc,ite_eq_right hz,ite_eq_left hh]

theorem resample_loop_total (ws : List UInt64) (w : UInt64) :
    resampleLoop ws w ≠ .inconsistent := by
  rw [resample_loop_refines]
  exact resample_no_inconsistent _ _

theorem resample_loop_count (ws : List UInt64) (i : Nat)
    (hb : 0 < totalWeight ws ∧ totalWeight ws ≤ 2^64) (hi : i < ws.length) :
    ((Finset.range (2^64)).filter (fun w => resampleLoop ws (UInt64.ofNat w) = .ancestor i)).card =
      weightAt (ws.map UInt64.toNat) i * (2^64/totalWeight ws) := by
  simp only [resample_loop_refines]
  exact resample_ancestor_count ws i hb hi

/-- Branch-for-branch model of the raw signed-grid native decision. -/
def mhBranch (u a b : Int64 × Int64) : MhResult :=
  if u.2 < u.1 ∨ a.2 < a.1 ∨ b.2 < b.1 then .invalidInterval
  else match sub64 a.1 b.2, sub64 a.2 b.1 with
  | some lo, some hi =>
    if u.2 ≤ minZero64 lo then .accept
    else if minZero64 hi < u.1 then .reject else .ambiguous
  | _, _ => .overflow

theorem mh_branch_valid (u a b : Grid64) :
    mhBranch (u.lo,u.hi) (a.lo,a.hi) (b.lo,b.hi) = mhChecked u a b := by
  have hn : ¬ (u.hi < u.lo ∨ a.hi < a.lo ∨ b.hi < b.lo) := by
    simp only [Int64.lt_iff_toInt_lt]
    have hu := Int64.le_iff_toInt_le.mp u.ordered
    have ha := Int64.le_iff_toInt_le.mp a.ordered
    have hb := Int64.le_iff_toInt_le.mp b.ordered
    omega
  unfold mhBranch mhChecked mh64
  dsimp only
  rw [ite_eq_right hn,sub64_refines,sub64_refines]
  cases hs : subtract64 a b with
  | none =>
    unfold subtract64 at hs
    split at hs
    next => contradiction
    next hbad =>
      split
      next lo hi h1 h2 => exact False.elim (hbad lo hi h1 h2)
      next => rfl
  | some c =>
    unfold subtract64 at hs
    split at hs
    next lo hi h1 h2 =>
      rw [← Option.some.inj hs]
      conv_lhs => rw [h1,h2]
      simp only [Option.map_some,Option.getD_some,clamp64,compare64]
      by_cases h : u.hi ≤ minZero64 lo
      · simp [h,decisionResult]
      · by_cases h' : minZero64 hi < u.lo <;> simp [h,h',decisionResult]
    next => contradiction

theorem mh_branch_refines (u a b : Int64 × Int64) : mhBranch u a b = mhRaw u a b := by
  by_cases hn : u.2 < u.1 ∨ a.2 < a.1 ∨ b.2 < b.1
  · rw [mhBranch,ite_eq_left hn,(mh_raw_invalid_iff u a b).mpr hn]
  · have hu : u.1 ≤ u.2 := by
      rw [Int64.le_iff_toInt_le]
      simp only [Int64.lt_iff_toInt_lt] at hn
      omega
    have ha : a.1 ≤ a.2 := by
      rw [Int64.le_iff_toInt_le]
      simp only [Int64.lt_iff_toInt_lt] at hn
      omega
    have hb : b.1 ≤ b.2 := by
      rw [Int64.le_iff_toInt_le]
      simp only [Int64.lt_iff_toInt_lt] at hn
      omega
    let ug : Grid64 := ⟨u.1,u.2,hu⟩
    let ag : Grid64 := ⟨a.1,a.2,ha⟩
    let bg : Grid64 := ⟨b.1,b.2,hb⟩
    exact (mh_branch_valid ug ag bg).trans (mh_raw_valid ug ag bg).symm

/-- The two 32-bit casts made by the decoder cannot truncate. -/
theorem decode_casts_exact (c : Counter64) :
    (decode c).chain.toNat = c.chainPurpose.toNat / 2^32 ∧
    (decode c).purpose.toNat = c.chainPurpose.toNat % 2^32 := by
  have hc := c.chainPurpose.toNat_lt
  have hd : c.chainPurpose.toNat / 2^32 < 2^32 := by omega
  have hm : c.chainPurpose.toNat % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  simp only [decode,UInt32.toNat_ofNat',Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hm,and_self]

theorem encode_decode (c : Counter64) : encode (decode c) = c := by
  have h := decode_casts_exact c
  cases c with
  | mk run cp transition draw =>
    simp only [encode,decode]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [pack32_value]
    change (decode ⟨run,cp,transition,draw⟩).chain.toNat * 2^32 +
      (decode ⟨run,cp,transition,draw⟩).purpose.toNat = cp.toNat
    rw [h.1,h.2]
    dsimp only
    have he := Nat.mod_add_div cp.toNat (2^32)
    omega

/-- First resolved supplied word. `none` means the tape was exhausted,
not that a rejected numerical decision should be silently accepted. -/
def firstResolved {W A : Type*} (step : W → Option A) : List W → Option (Nat × A)
  | [] => none
  | w::ws => match step w with
    | some a => some (0,a)
    | none => (firstResolved step ws).map (fun p => (p.1+1,p.2))

theorem first_resolved_none {W A : Type*} (step : W → Option A) (ws : List W) :
    firstResolved step ws = none ↔ ∀ w ∈ ws, step w = none := by
  induction ws with
  | nil => simp [firstResolved]
  | cons w ws ih =>
    cases h : step w with
    | none => simp [firstResolved,h,ih]
    | some a => simp [firstResolved,h]

theorem first_resolved_prefix {W A : Type*} (step : W → Option A) (ws : List W) (k : Nat) (a : A)
    (h : firstResolved step ws = some (k,a)) :
    ∃ preWords suffix w, ws = preWords ++ w::suffix ∧ preWords.length = k ∧
      (∀ x ∈ preWords, step x = none) ∧ step w = some a := by
  induction ws generalizing k with
  | nil => simp [firstResolved] at h
  | cons w ws ih =>
    cases hw : step w with
    | some b =>
      simp only [firstResolved,hw,Option.some.injEq,Prod.mk.injEq] at h
      exact ⟨[],ws,w,rfl,h.1,by simp,by rw [hw,h.2]⟩
    | none =>
      cases hs : firstResolved step ws with
      | none => simp [firstResolved,hw,hs] at h
      | some p =>
        obtain ⟨j,b⟩ := p
        simp only [firstResolved,hw,hs,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rw [h.2] at hs
        obtain ⟨preWords,suffix,v,he,hlen,hp,hv⟩ := ih j hs
        refine ⟨w::preWords,suffix,v,by simp [he],by simp [hlen,h.1],?_,hv⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw
        · exact hp x hx

theorem first_resolved_append {W A : Type*} (step : W → Option A) (xs ys : List W) :
    firstResolved step (xs++ys) = match firstResolved step xs with
      | some p => some p
      | none => (firstResolved step ys).map (fun p => (xs.length+p.1,p.2)) := by
  induction xs with
  | nil =>
    cases hy : firstResolved step ys with
    | none => simp [firstResolved,hy]
    | some p => cases p; simp [firstResolved,hy]
  | cons w ws ih =>
    cases h : step w with
    | some a => simp [firstResolved,h]
    | none =>
      simp only [List.cons_append,firstResolved,h,ih]
      cases hs : firstResolved step ws with
      | some p => rfl
      | none =>
        cases hy : firstResolved step ys with
        | none => rfl
        | some p =>
          cases p with
          | mk k a => simp only [Option.map_some,List.length_cons]; congr 2; omega

/-- Only the random-word retry branch consumes another supplied word.
All invalid input and overflow results are returned unchanged. -/
def resampleAttempt (ws : List UInt64) (w : UInt64) : Option ResampleResult :=
  match resampleLoop ws w with
  | .retry => none
  | result => some result

theorem resample_attempt_retry (ws : List UInt64) (w : UInt64) :
    resampleAttempt ws w = none ↔ (0 < totalWeight ws ∧ totalWeight ws ≤ 2^64) ∧
      2^64 / totalWeight ws * totalWeight ws ≤ w.toNat := by
  have he : resampleAttempt ws w = none ↔ resampleOne ws w = .retry := by
    rw [resampleAttempt,resample_loop_refines]
    cases resampleOne ws w <;> simp
  rw [he,resample_retry_iff]

theorem resample_tape_ancestor (ws words : List UInt64) (k i : Nat)
    (h : firstResolved (resampleAttempt ws) words = some (k,.ancestor i)) :
    k < words.length ∧ i < ws.length ∧ 0 < weightAt (ws.map UInt64.toNat) i := by
  obtain ⟨preWords,suffix,w,he,hlen,_,hv⟩ := first_resolved_prefix _ _ _ _ h
  have hs : resampleLoop ws w = .ancestor i := by
    unfold resampleAttempt at hv
    cases hw : resampleLoop ws w <;> simp_all
  have hb := resample_ancestor_sound ws w i (by rwa [← resample_loop_refines])
  refine ⟨?_,hb⟩
  rw [he,List.length_append,List.length_cons,hlen]
  omega

end AxiomInfer.L4Campaign.Round95

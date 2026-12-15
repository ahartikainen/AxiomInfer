import AxiomInferRound95.WordLoops

set_option autoImplicit false
set_option maxRecDepth 1024
namespace AxiomInfer.L4Campaign.Round96
open AxiomInfer.NativeReference AxiomInfer.L4Campaign.Round95 AxiomInfer.Execution AxiomInfer.Numerics

/-! Typed semantics for the arithmetic/control-flow abstraction of the ten
reviewed optimized Rust MIR bodies. Outer `none` in a trap-aware model means
an assertion or iterator-count overflow, not a normal Rust `None` result.
Valid immutable slice iteration is a stated abstraction: this file does not
model Rust pointer provenance, the standard-library iterator implementation,
or compiler correctness. The host audit binds the complete MIR text to the
reviewed abstraction and is itself part of the trusted boundary. -/

def mirAddU (a b : UInt64) : Option UInt64 :=
  if 2^64 ≤ a.toNat+b.toNat then none else some (a+b)

def mirMulU (a b : UInt64) : Option UInt64 :=
  if 2^64 ≤ a.toNat*b.toNat then none else some (a*b)

theorem mir_add_u_refines (a b : UInt64) : mirAddU a b = checkedAddU a b := by
  by_cases h : a.toNat+b.toNat < 2^64
  · have hn : ¬ 2^64 ≤ a.toNat+b.toNat := by omega
    simp only [mirAddU,hn,ite_false,checkedAddU,narrowUnsigned,h,ite_true,Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']
  · have hn : 2^64 ≤ a.toNat+b.toNat := by omega
    rw [mirAddU,ite_eq_left hn,checkedAddU,narrowUnsigned,ite_eq_right h]

theorem mir_mul_u_refines (a b : UInt64) : mirMulU a b = checkedMulU a b := by
  by_cases h : a.toNat*b.toNat < 2^64
  · have hn : ¬ 2^64 ≤ a.toNat*b.toNat := by omega
    simp only [mirMulU,hn,ite_false,checkedMulU,narrowUnsigned,h,ite_true,Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul,UInt64.toNat_ofNat']
  · have hn : 2^64 ≤ a.toNat*b.toNat := by omega
    rw [mirMulU,ite_eq_left hn,checkedMulU,narrowUnsigned,ite_eq_right h]

/-- `AddUnchecked` in the success block is the wrapped addition, justified
by the immediately dominating nonoverflow branch. -/
theorem add_unchecked_exact (a b : UInt64) (h : ¬ 2^64 ≤ a.toNat+b.toNat) :
    (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]

def mirPack (radix high low : UInt64) : Option UInt64 :=
  if radix ≤ low then none else
    match mirMulU high radix with
    | none => none
    | some p => mirAddU p low

theorem mir_pack_refines (radix high low : UInt64) :
    mirPack radix high low = packPair radix.toNat high.toNat low.toNat := by
  rw [← pack_loop_refines]
  simp only [mirPack,packLoop,UInt64.le_iff_toNat_le,mir_mul_u_refines,mir_add_u_refines]
  split
  · rfl
  · cases checkedMulU high radix <;> rfl

theorem mir_pack_exact (radix high low out : UInt64) :
    mirPack radix high low = some out ↔ low.toNat < radix.toNat ∧
      high.toNat*radix.toNat+low.toNat < 2^64 ∧
      out.toNat = high.toNat*radix.toNat+low.toNat := by
  rw [mir_pack_refines,pack_pair_exact]

def mirMh (u a b : Int64 × Int64) : MhResult :=
  if u.2 < u.1 ∨ a.2 < a.1 ∨ b.2 < b.1 then .invalidInterval
  else match mirChecked .sub a.1 b.2, mirChecked .sub a.2 b.1 with
  | some lo, some hi =>
    if u.2 ≤ minZero64 lo then .accept
    else if minZero64 hi < u.1 then .reject else .ambiguous
  | _, _ => .overflow

theorem mir_mh_refines (u a b : Int64 × Int64) : mirMh u a b = mhRaw u a b := by
  rw [← mh_branch_refines]
  simp only [mirMh,mhBranch,mir_sub64_refines]
  split
  · rfl
  · cases sub64 a.1 b.2 <;> cases sub64 a.2 b.1 <;> rfl

/-- Fixed-width 128-bit words: use Lean's actual BitVec multiplication,
addition, unsigned division and remainder rather than unbounded arithmetic
at the execution boundary. -/
def wide (w : UInt64) : BitVec 128 := BitVec.ofNat 128 w.toNat

def cap128 : BitVec 128 := BitVec.ofNat 128 (2^64)

theorem wide_exact (w : UInt64) : (wide w).toNat = w.toNat := by
  rw [wide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have hw := w.toNat_lt
  omega

theorem cap128_exact : cap128.toNat = 2^64 := by decide

def checkedAddBV {n : Nat} (a b : BitVec n) : Option (BitVec n) :=
  if a.uaddOverflow b then none else some (a+b)

def checkedMulBV {n : Nat} (a b : BitVec n) : Option (BitVec n) :=
  if a.umulOverflow b then none else some (a*b)

theorem checked_add_bv_success {n : Nat} (a b : BitVec n)
    (h : a.toNat+b.toNat < 2^n) :
    checkedAddBV a b = some (a+b) ∧ (a+b).toNat = a.toNat+b.toNat := by
  have hn : ¬ 2^n ≤ a.toNat+b.toNat := by omega
  simp [checkedAddBV,BitVec.uaddOverflow,hn,BitVec.toNat_add,Nat.mod_eq_of_lt h]

theorem checked_add_bv_failure {n : Nat} (a b : BitVec n) :
    checkedAddBV a b = none ↔ 2^n ≤ a.toNat+b.toNat := by
  by_cases h : 2^n ≤ a.toNat+b.toNat <;> simp [checkedAddBV,BitVec.uaddOverflow,h]

theorem checked_mul_bv_success {n : Nat} (a b : BitVec n)
    (h : a.toNat*b.toNat < 2^n) :
    checkedMulBV a b = some (a*b) ∧ (a*b).toNat = a.toNat*b.toNat := by
  have hn : ¬ 2^n ≤ a.toNat*b.toNat := by omega
  simp [checkedMulBV,BitVec.umulOverflow,hn,BitVec.toNat_mul,Nat.mod_eq_of_lt h]

theorem checked_mul_bv_failure {n : Nat} (a b : BitVec n) :
    checkedMulBV a b = none ↔ 2^n ≤ a.toNat*b.toNat := by
  by_cases h : 2^n ≤ a.toNat*b.toNat <;> simp [checkedMulBV,BitVec.umulOverflow,h]

/-- `bounded_rank` checks zero and capacity before division. Its multiply
assertion is represented by outer `none` if overflow ever occurs. -/
def mirRank (bound : BitVec 128) (word : UInt64) : Option RankResult :=
  if bound.toNat = 0 ∨ 2^64 < bound.toNat then some .invalidBound else
    match checkedMulBV (cap128 / bound) bound with
    | none => none
    | some cutoff =>
      if cutoff.toNat ≤ (wide word).toNat then some .retry
      else some (.rank (UInt64.ofNat ((wide word) % bound).toNat).toNat)

theorem rank_cutoff_mir_safe (bound : BitVec 128) :
    checkedMulBV (cap128 / bound) bound = some ((cap128 / bound)*bound) ∧
    ((cap128 / bound)*bound).toNat = 2^64/bound.toNat*bound.toNat := by
  have h : (cap128 / bound).toNat*bound.toNat < 2^128 := by
    rw [BitVec.toNat_udiv,cap128_exact]
    have hb := rank_cutoff_capacity bound.toNat
    omega
  have e := checked_mul_bv_success (cap128 / bound) bound h
  exact ⟨e.1,by rw [e.2,BitVec.toNat_udiv,cap128_exact]⟩

theorem rank_cast_mir_exact (bound : BitVec 128) (word : UInt64) :
    (UInt64.ofNat ((wide word) % bound).toNat).toNat = word.toNat % bound.toNat := by
  have h : word.toNat % bound.toNat < 2^64 :=
    lt_of_le_of_lt (Nat.mod_le _ _) word.toNat_lt
  rw [UInt64.toNat_ofNat',BitVec.toNat_umod,wide_exact,Nat.mod_eq_of_lt h]

theorem mir_rank_refines (bound : BitVec 128) (word : UInt64) :
    mirRank bound word = some (rankWord bound.toNat word) := by
  unfold mirRank
  rw [← rank_wide_refines]
  by_cases h : bound.toNat = 0 ∨ 2^64 < bound.toNat
  · rw [ite_eq_left h,rankWide,ite_eq_left h]
  · rw [ite_eq_right h,(rank_cutoff_mir_safe bound).1]
    simp only [(rank_cutoff_mir_safe bound).2,wide_exact,rank_cast_mir_exact,rankWide,ite_eq_right h]
    split <;> rfl

/-- `Enumerate::next` consumes one valid slice element and increments the
index before the branch. This models its abstract list/count contract,
including a possible index overflow outside the admitted slice domain. -/
def mirScanFrom (offset rank : UInt64) : List UInt64 → Option (Option Nat)
  | [] => some none
  | w::ws =>
    match mirAddU offset 1 with
    | none => none
    | some next =>
      if rank < w then some (some offset.toNat)
      else if rank.toNat < w.toNat then none
      else mirScanFrom next (rank-w) ws

theorem mir_scan_refines (ws : List UInt64) (offset rank : UInt64)
    (h : offset.toNat+ws.length < 2^64) :
    mirScanFrom offset rank ws = some (scanFrom offset.toNat rank ws) := by
  induction ws generalizing offset rank with
  | nil => rfl
  | cons w ws ih =>
    have hf : offset.toNat+1 < 2^64 := by simp only [List.length_cons] at h; omega
    have he : mirAddU offset 1 = some (UInt64.ofNat (offset.toNat+1)) := by
      rw [mir_add_u_refines,checkedAddU,narrowUnsigned]
      change (if offset.toNat+1 < 2^64 then some (UInt64.ofNat (offset.toNat+1)) else none) = _
      rw [ite_eq_left hf]
    have hv : (UInt64.ofNat (offset.toNat+1)).toNat = offset.toNat+1 := by
      rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hf]
    have hn : (UInt64.ofNat (offset.toNat+1)).toNat+ws.length < 2^64 := by
      rw [hv]; simp only [List.length_cons] at h; omega
    unfold mirScanFrom scanFrom
    rw [he]
    by_cases hr : rank < w
    · simp [hr]
    · have hnot : ¬ rank.toNat < w.toNat := fun hh => hr (UInt64.lt_iff_toNat_lt.mpr hh)
      simp only [hr,ite_false,hnot]
      rw [ih _ _ hn,hv]

theorem mir_select_refines (ws : List UInt64) (rank : UInt64) (h : ws.length < 2^64) :
    mirScanFrom 0 rank ws = some (selectWord ws rank) := by
  rw [mir_scan_refines ws 0 rank (by simpa using h)]
  exact congrArg some (scan_zero_refines ws rank)

theorem mir_scan_subtraction_exact (rank w : UInt64) (h : ¬ rank < w) :
    (rank-w).toNat = rank.toNat-w.toNat := by
  apply UInt64.toNat_sub_of_le
  exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt (fun hn => h (UInt64.lt_iff_toNat_lt.mpr hn)))

/-- Outer `none` represents the u128 overflow assertion. Inner `none`
represents the normal WeightOverflow result after exceeding 2^64. -/
def mirAccumulate (acc : BitVec 128) : List UInt64 → Option (Option Nat)
  | [] => some (some acc.toNat)
  | w::ws => match checkedAddBV acc (wide w) with
    | none => none
    | some next => if 2^64 < next.toNat then some none else mirAccumulate next ws

theorem mir_accumulate_refines (ws : List UInt64) (acc : BitVec 128)
    (h : acc.toNat ≤ 2^64) :
    mirAccumulate acc ws = some (accumulate (2^64) acc.toNat ws) := by
  induction ws generalizing acc with
  | nil => rw [mirAccumulate,accumulate,ite_eq_left h]
  | cons w ws ih =>
    have hf : acc.toNat+(wide w).toNat < 2^128 := by
      rw [wide_exact]
      have hn := accumulate_intermediate_fits acc.toNat w h
      omega
    obtain ⟨he,hv⟩ := checked_add_bv_success acc (wide w) hf
    rw [wide_exact] at hv
    unfold mirAccumulate accumulate
    rw [he]
    simp only [hv]
    by_cases ho : 2^64 < acc.toNat+w.toNat
    · rw [ite_eq_left ho,ite_eq_left ho]
    · simp only [ho,ite_false]
      rw [ih _ (by rw [hv]; omega),hv]

def mirResample (ws : List UInt64) (word : UInt64) : Option ResampleResult :=
  match mirAccumulate 0 ws with
  | none => none
  | some none => some .weightOverflow
  | some (some total) =>
    if total = 0 then some .zeroTotal else
    match mirRank (BitVec.ofNat 128 total) word with
    | none => none
    | some .retry => some .retry
    | some .invalidBound => some .inconsistent
    | some (.rank rank) =>
      match mirScanFrom 0 (UInt64.ofNat rank) ws with
      | none => none
      | some none => some .inconsistent
      | some (some i) => some (.ancestor i)

theorem mir_resample_refines (ws : List UInt64) (word : UInt64) (h : ws.length < 2^64) :
    mirResample ws word = some (resampleOne ws word) := by
  unfold mirResample
  rw [mir_accumulate_refines ws 0 (by decide),← resample_loop_refines]
  change (match some (accumulate (2^64) 0 ws) with
    | none => none
    | some none => some .weightOverflow
    | some (some total) =>
      if total = 0 then some .zeroTotal else
      match mirRank (BitVec.ofNat 128 total) word with
      | none => none
      | some .retry => some .retry
      | some .invalidBound => some .inconsistent
      | some (.rank rank) =>
        match mirScanFrom 0 (UInt64.ofNat rank) ws with
        | none => none
        | some none => some .inconsistent
        | some (some i) => some (.ancestor i)) = some (resampleLoop ws word)
  unfold resampleLoop
  cases ht : accumulate (2^64) 0 ws with
  | none => rfl
  | some total =>
    have hb : total ≤ 2^64 := by
      rw [accumulate_exact,Nat.zero_add] at ht
      split at ht
      · have hv := Option.some.inj ht; omega
      · contradiction
    have hv : (BitVec.ofNat 128 total).toNat = total := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp only [mir_rank_refines,hv,rank_wide_refines,mir_select_refines ws _ h,scan_zero_refines]
    by_cases hz : total = 0
    · simp [hz]
    · simp only [hz,ite_false]
      cases rankWord total word with
      | invalidBound => rfl
      | retry => rfl
      | rank r => cases hs : selectWord ws (UInt64.ofNat r) <;> simp only [hs]

/-- The extra guard of the common pack operation is unreachable for a
widened u32. The two remaining branches are exactly the checked multiply
and add in the encoder. -/
theorem encoder_guard_unreachable (a : Address64) : ¬ (4294967296 : UInt64) ≤ a.purpose.toUInt64 := by
  have hr : (4294967296 : UInt64).toNat = 2^32 := by
    rw [UInt64.toNat_ofNat]
    decide
  rw [UInt64.le_iff_toNat_le,hr,UInt32.toNat_toUInt64]
  exact Nat.not_le.mpr a.purpose.toNat_lt

def mirEncode (a : Address64) : Option Counter64 :=
  (mirPack 4294967296 a.chain.toUInt64 a.purpose.toUInt64).map
    (fun cp => ⟨a.run,cp,a.transition,a.draw⟩)

theorem mir_encoder_steps (a : Address64) :
    mirPack 4294967296 a.chain.toUInt64 a.purpose.toUInt64 =
      (match mirMulU a.chain.toUInt64 4294967296 with
       | none => none
       | some p => mirAddU p a.purpose.toUInt64) := by
  rw [mirPack,ite_eq_right (encoder_guard_unreachable a)]

theorem mir_encode_refines (a : Address64) : mirEncode a = some (encode a) := by
  have hr : (4294967296 : UInt64).toNat = 2^32 := by
    rw [UInt64.toNat_ofNat]
    decide
  have hp := a.purpose.toNat_lt
  have hv := pack32_value a.chain a.purpose
  have hb := (pack32 a.chain a.purpose).toNat_lt
  rw [hv] at hb
  have he : mirPack 4294967296 a.chain.toUInt64 a.purpose.toUInt64 = some (pack32 a.chain a.purpose) := by
    apply (mir_pack_exact _ _ _ _).mpr
    rw [hr,UInt32.toNat_toUInt64,UInt32.toNat_toUInt64]
    exact ⟨hp,hb,hv⟩
  rw [mirEncode,he,Option.map_some,encode]

def mirDecode (c : Counter64) : Address64 :=
  ⟨c.run,UInt32.ofNat (c.chainPurpose / UInt64.ofNat (2^32)).toNat,
    c.transition,UInt32.ofNat (c.chainPurpose % UInt64.ofNat (2^32)).toNat,c.draw⟩

theorem mir_decode_refines (c : Counter64) : mirDecode c = decode c := by
  simp [mirDecode,decode,UInt64.toNat_div,UInt64.toNat_mod]

theorem mir_codec_roundtrip (a : Address64) :
    (mirEncode a).map mirDecode = some a := by
  rw [mir_encode_refines,Option.map_some,mir_decode_refines,decode_encode]

theorem mir_codec_reverse (c : Counter64) : mirEncode (mirDecode c) = some c := by
  rw [mir_decode_refines,mir_encode_refines,encode_decode]

/-- Re-expose the exact signed operation theorems in the MIR bridge
inventory, including all overflow outcomes. -/
theorem mir_signed_add (a b : Int64) : mirChecked .add a b = add64 a b := mir_add64_refines _ _
theorem mir_signed_sub (a b : Int64) : mirChecked .sub a b = sub64 a b := mir_sub64_refines _ _
theorem mir_signed_mul (a b : Int64) : mirChecked .mul a b = mul64 a b := mir_mul64_refines _ _

end AxiomInfer.L4Campaign.Round96

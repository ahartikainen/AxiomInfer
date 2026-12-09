import AxiomInfer.Numerics.Dyadic
import Init.Data.SInt.Lemmas
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- Signed 64-bit endpoints. No wrapped result may silently become an enclosure. -/
structure Grid64 where
  lo : Int64
  hi : Int64
  ordered : lo ≤ hi

def widen64 (a : Grid64) : GridInterval :=
  ⟨a.lo.toInt, a.hi.toInt, Int64.le_iff_toInt_le.mp a.ordered⟩

def fits64 (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

instance (x : Int) : Decidable (fits64 x) := inferInstanceAs (Decidable (_ ∧ _))

/-- Exact range test before casting to a word. Failure is explicit. -/
def narrow64 (x : Int) : Option Int64 :=
  if fits64 x then some (Int64.ofInt x) else none

theorem narrow64_some (x : Int) (y : Int64) (h : narrow64 x = some y) :
    y.toInt = x := by
  unfold narrow64 at h
  split at h
  next hf =>
    have he := Option.some.inj h
    rw [← he]
    exact Int64.toInt_ofInt_of_le hf.1 hf.2
  next => contradiction

theorem narrow64_none (x : Int) : narrow64 x = none ↔ ¬ fits64 x := by
  unfold narrow64
  split <;> simp_all

/-- Word-only overflow guard. Its additions are themselves proven safe:
minValue+b when b>0 and maxValue+b when b<=0. No widened arithmetic is
needed on the fast path. -/
def subFits64 (a b : Int64) : Bool :=
  if 0 < b then decide (Int64.minValue + b ≤ a)
  else decide (a ≤ Int64.maxValue + b)

theorem sub_fits64_iff (a b : Int64) : subFits64 a b = true ↔ fits64 (a.toInt - b.toInt) := by
  have ha₁ := Int64.le_toInt a
  have ha₂ := Int64.toInt_lt a
  have hb₁ := Int64.le_toInt b
  have hb₂ := Int64.toInt_lt b
  unfold subFits64 fits64
  by_cases hb : 0 < b
  · have hb' : 0 < b.toInt := by simpa [Int64.lt_iff_toInt_lt] using hb
    have he : (Int64.minValue + b).toInt = -2^63 + b.toInt := by
      rw [Int64.toInt_add, Int64.toInt_minValue]
      apply Int.bmod_eq_of_le <;> omega
    simp only [hb, if_true, decide_eq_true_eq, Int64.le_iff_toInt_le, he]
    omega
  · have hb' : b.toInt ≤ 0 := by
      have hh : ¬ 0 < b.toInt := by simpa [Int64.lt_iff_toInt_lt] using hb
      omega
    have he : (Int64.maxValue + b).toInt = 2^63 - 1 + b.toInt := by
      rw [Int64.toInt_add, Int64.toInt_maxValue]
      apply Int.bmod_eq_of_le <;> omega
    simp only [hb, if_false, decide_eq_true_eq, Int64.le_iff_toInt_le, he]
    omega

/-- The guarded signed subtraction only returns the word operation when
its mathematical result lies in the representable range. -/
def checkedSub64 (a b : Int64) : Option Int64 :=
  if subFits64 a b then some (a - b) else none

theorem checked_sub64_some (a b c : Int64) (h : checkedSub64 a b = some c) :
    c.toInt = a.toInt - b.toInt := by
  unfold checkedSub64 at h
  split at h
  next hf =>
    have hb := (sub_fits64_iff a b).mp hf
    rw [← Option.some.inj h, Int64.toInt_sub]
    apply Int.bmod_eq_of_le
    · exact hb.1
    · exact hb.2
  next => contradiction

theorem checked_sub64_none (a b : Int64) :
    checkedSub64 a b = none ↔ ¬ fits64 (a.toInt - b.toInt) := by
  unfold checkedSub64
  by_cases h : subFits64 a b = true
  · simp [h, (sub_fits64_iff a b).mp h]
  · simp [h, ← sub_fits64_iff a b]

/-- A proof-carrying enclosure after checked endpoint subtraction. -/
def subtract64 (a b : Grid64) : Option Grid64 :=
  match h₁ : checkedSub64 a.lo b.hi, h₂ : checkedSub64 a.hi b.lo with
  | some lo, some hi => some ⟨lo, hi, Int64.le_iff_toInt_le.mpr (by
      rw [checked_sub64_some _ _ _ h₁, checked_sub64_some _ _ _ h₂]
      exact sub_le_sub (Int64.le_iff_toInt_le.mp a.ordered) (Int64.le_iff_toInt_le.mp b.ordered))⟩
  | _, _ => none

theorem subtract64_refines (a b c : Grid64) (h : subtract64 a b = some c) :
    widen64 c = gridSubtract (widen64 a) (widen64 b) := by
  unfold subtract64 at h
  split at h
  next lo hi h₁ h₂ =>
    rw [← Option.some.inj h]
    simp only [widen64, gridSubtract]
    congr 1 <;> apply checked_sub64_some <;> assumption
  next => contradiction

/-- Signed minimum with zero is comparison-only. -/
def minZero64 (a : Int64) : Int64 := if a ≤ 0 then a else 0

theorem min_zero64_refines (a : Int64) : (minZero64 a).toInt = min 0 a.toInt := by
  unfold minZero64
  split
  next h =>
    rw [min_eq_right]
    simpa [Int64.le_iff_toInt_le] using h
  next h =>
    rw [Int64.toInt_zero, min_eq_left]
    have hh : ¬ a.toInt ≤ 0 := by
      simpa [Int64.le_iff_toInt_le] using h
    exact le_of_lt (lt_of_not_ge hh)

def clamp64 (a : Grid64) : Grid64 :=
  ⟨minZero64 a.lo, minZero64 a.hi, Int64.le_iff_toInt_le.mpr (by
    rw [min_zero64_refines, min_zero64_refines]
    exact min_le_min le_rfl (Int64.le_iff_toInt_le.mp a.ordered))⟩

theorem clamp64_refines (a : Grid64) : widen64 (clamp64 a) = gridClamp (widen64 a) := by
  simp only [widen64, clamp64, gridClamp, min_zero64_refines]

def compare64 (lhs rhs : Grid64) : Decision :=
  if lhs.hi ≤ rhs.lo then .accept
  else if rhs.hi < lhs.lo then .reject
  else .ambiguous

theorem compare64_refines (lhs rhs : Grid64) :
    compare64 lhs rhs = gridCompare (widen64 lhs) (widen64 rhs) := by
  by_cases h : lhs.hi.toInt ≤ rhs.lo.toInt
  · simp [compare64, gridCompare, widen64, Int64.le_iff_toInt_le, h]
  · by_cases h₂ : rhs.hi.toInt < lhs.lo.toInt
    · simp [compare64, gridCompare, widen64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, h, h₂]
    · simp [compare64, gridCompare, widen64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, h, h₂]

/-- A fast-path result of none is an overflow/refinement request, not rejection. -/
def mh64 (u a b : Grid64) : Option Decision :=
  (subtract64 a b).map (fun c => compare64 u (clamp64 c))

theorem mh64_refines (u a b : Grid64) (result : Decision) (h : mh64 u a b = some result) :
    gridMH (widen64 u) (widen64 a) (widen64 b) = result := by
  unfold mh64 at h
  cases hs : subtract64 a b with
  | none => simp [hs] at h
  | some c =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    rw [← h, compare64_refines, clamp64_refines, subtract64_refines _ _ _ hs]
    rfl

theorem mh64_accept_sound (p : Nat) (u a b : Grid64) (logu old new : ℝ)
    (hu : Contains (gridEnclosure p (widen64 u)) logu)
    (ha : Contains (gridEnclosure p (widen64 a)) old)
    (hb : Contains (gridEnclosure p (widen64 b)) new)
    (h : mh64 u a b = some .accept) : logu ≤ min 0 (old-new) :=
  grid_mh_accept_sound p _ _ _ _ _ _ hu ha hb (mh64_refines _ _ _ _ h)

theorem mh64_reject_sound (p : Nat) (u a b : Grid64) (logu old new : ℝ)
    (hu : Contains (gridEnclosure p (widen64 u)) logu)
    (ha : Contains (gridEnclosure p (widen64 a)) old)
    (hb : Contains (gridEnclosure p (widen64 b)) new)
    (h : mh64 u a b = some .reject) : min 0 (old-new) < logu :=
  grid_mh_reject_sound p _ _ _ _ _ _ hu ha hb (mh64_refines _ _ _ _ h)

end AxiomInfer.Numerics

import AxiomInfer.Numerics.LocalBinaryRound
import Mathlib.Data.Int.Lemmas

set_option autoImplicit false
namespace AxiomInfer.Numerics

/-- The nearest-even integer is a closest integer, including ties. -/
theorem nearest_even_optimal (x : ℚ) (k : Int) :
    |(nearestEven x : ℚ)-x| ≤ |(k : ℚ)-x| := by
  have hn := nearest_even_error x
  by_cases he : k = nearestEven x
  · simp [he]
  · have hd : (1 : Int) ≤ |k-nearestEven x| := by
      have hne : k-nearestEven x ≠ 0 := sub_ne_zero.mpr he
      by_cases h : 0 ≤ k-nearestEven x
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos (le_of_not_ge h)]; omega
    have hd' : (1 : ℚ) ≤ |(k : ℚ)-(nearestEven x : ℚ)| := by exact_mod_cast hd
    have ht := abs_sub_le (k : ℚ) x (nearestEven x : ℚ)
    rw [abs_sub_comm x] at ht
    linarith

/-- Projection on a finite integer interval cannot worsen distance to
any member of that interval. Used at the edge of each exponent lattice. -/
def clampInteger (lo hi k : Int) : Int := max lo (min hi k)

theorem clamp_integer_bounds (lo hi k : Int) (h : lo ≤ hi) :
    lo ≤ clampInteger lo hi k ∧ clampInteger lo hi k ≤ hi :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clamp_nearest_optimal (x : ℚ) (lo hi k : Int) (hl : lo ≤ k) (hh : k ≤ hi) :
    |(clampInteger lo hi (nearestEven x) : ℚ)-x| ≤ |(k : ℚ)-x| := by
  have h := nearest_even_error x
  have hle := (abs_le.mp h).2
  have hge := (abs_le.mp h).1
  by_cases hb : nearestEven x < lo
  · have hn : nearestEven x < hi := lt_of_lt_of_le hb (le_trans hl hh)
    have he : clampInteger lo hi (nearestEven x) = lo := by
      simp [clampInteger,min_eq_right hn.le,max_eq_left hb.le]
    rw [he]
    have hgap : nearestEven x + 1 ≤ lo := by omega
    have hg : (nearestEven x : ℚ)+1 ≤ (lo : ℚ) := by exact_mod_cast hgap
    have hl' : (lo : ℚ) ≤ (k : ℚ) := by exact_mod_cast hl
    rw [abs_of_nonneg (by linarith : 0 ≤ (lo : ℚ)-x),abs_of_nonneg (by linarith : 0 ≤ (k : ℚ)-x)]
    linarith
  · by_cases ht : hi < nearestEven x
    · have he : clampInteger lo hi (nearestEven x) = hi := by
        simp [clampInteger,min_eq_left ht.le,max_eq_right (le_trans hl hh)]
      rw [he]
      have hgap : hi+1 ≤ nearestEven x := by omega
      have hg : (hi : ℚ)+1 ≤ (nearestEven x : ℚ) := by exact_mod_cast hgap
      have hh' : (k : ℚ) ≤ (hi : ℚ) := by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith : (hi : ℚ)-x ≤ 0),abs_of_nonpos (by linarith : (k : ℚ)-x ≤ 0)]
      linarith
    · have he : clampInteger lo hi (nearestEven x) = nearestEven x := by
        simp [clampInteger,min_eq_right (le_of_not_gt ht),max_eq_right (le_of_not_gt hb)]
      rw [he]
      exact nearest_even_optimal x k

def maxMantissa (p : Precision) : Int := (2^(format p).significand : Nat)-1

theorem mantissa_bounds (p : Precision) (m : Int) :
    m.natAbs < 2^(format p).significand ↔ -maxMantissa p ≤ m ∧ m ≤ maxMantissa p := by
  have hp : 0 < (2^(format p).significand : Nat) := by positivity
  unfold maxMantissa
  omega

def exponentList (p : Precision) : List Int :=
  (List.range ((format p).maxQuantumExponent-(format p).minQuantumExponent+1).toNat).map
    (fun n : Nat => (format p).minQuantumExponent + (n : Int))

theorem format_exponent_order (p : Precision) : (format p).minQuantumExponent ≤ (format p).maxQuantumExponent := by
  cases p <;> decide

theorem exponent_list_mem (p : Precision) (e : Int) : e ∈ exponentList p ↔
    (format p).minQuantumExponent ≤ e ∧ e ≤ (format p).maxQuantumExponent := by
  unfold exponentList
  simp only [List.mem_map,List.mem_range]
  have ho := format_exponent_order p
  constructor
  · rintro ⟨n,hn,rfl⟩
    omega
  · rintro ⟨hl,hh⟩
    refine ⟨(e-(format p).minQuantumExponent).toNat,?_,?_⟩
    · omega
    · omega

/-- Closest finite value on one exponent lattice. -/
def latticeCandidate (p : Precision) (x : ℚ) (e : Int) : BinaryValue :=
  ⟨clampInteger (-maxMantissa p) (maxMantissa p) (nearestEven (x/quantum e)),e⟩

theorem lattice_candidate_representable (p : Precision) (x : ℚ) (e : Int) (he : e ∈ exponentList p) :
    Representable p (latticeCandidate p x e) := by
  have h := (exponent_list_mem p e).mp he
  have hp : 0 ≤ maxMantissa p := by
    have hh : 0 < (2^(format p).significand : Nat) := by positivity
    unfold maxMantissa; omega
  exact ⟨h.1,h.2,(mantissa_bounds p _).mpr (clamp_integer_bounds _ _ _ (by omega))⟩

theorem lattice_candidate_optimal (p : Precision) (x : ℚ) (v : BinaryValue) (hv : Representable p v) :
    |(latticeCandidate p x v.exponent).value-x| ≤ |v.value-x| := by
  have hq := quantum_positive v.exponent
  have hm := (mantissa_bounds p v.mantissa).mp hv.2.2
  have h := clamp_nearest_optimal (x/quantum v.exponent) _ _ _ hm.1 hm.2
  have eq1 (m : Int) : (m : ℚ)*quantum v.exponent-x =
      ((m : ℚ)-x/quantum v.exponent)*quantum v.exponent := by
    rw [sub_mul,div_mul_cancel₀ _ hq.ne']
  change |(↑(clampInteger _ _ _) : ℚ)*quantum v.exponent-x| ≤ |(v.mantissa : ℚ)*quantum v.exponent-x|
  rw [eq1,eq1,abs_mul,abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_right h hq.le

/-- Exact, deliberately exhaustive reference. An optimized exponent search
must refine this closest-value objective. Equal errors prefer the first
candidate; full IEEE canonical tie and special-value semantics are not
claimed here. -/
def betterCandidate (x : ℚ) (a b : BinaryValue) : BinaryValue :=
  if |a.value-x| ≤ |b.value-x| then a else b

def bestCandidate (x : ℚ) (a : BinaryValue) : List BinaryValue → BinaryValue
  | [] => a
  | b::bs => bestCandidate x (betterCandidate x a b) bs

theorem better_candidate_member (x : ℚ) (a b : BinaryValue) : betterCandidate x a b = a ∨ betterCandidate x a b = b := by
  unfold betterCandidate; split <;> simp

theorem better_candidate_left (x : ℚ) (a b : BinaryValue) : |(betterCandidate x a b).value-x| ≤ |a.value-x| := by
  unfold betterCandidate; split <;> simp_all [le_of_not_ge]

theorem better_candidate_right (x : ℚ) (a b : BinaryValue) : |(betterCandidate x a b).value-x| ≤ |b.value-x| := by
  unfold betterCandidate; split <;> simp_all

theorem best_candidate_member (x : ℚ) (a : BinaryValue) (bs : List BinaryValue) : bestCandidate x a bs ∈ a::bs := by
  induction bs generalizing a with
  | nil => simp [bestCandidate]
  | cons b bs ih =>
    rw [bestCandidate]
    rcases List.mem_cons.mp (ih (betterCandidate x a b)) with he|hm
    · rw [he]; rcases better_candidate_member x a b with h|h <;> simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem best_candidate_optimal (x : ℚ) (a : BinaryValue) (bs : List BinaryValue) (b : BinaryValue)
    (hb : b ∈ a::bs) : |(bestCandidate x a bs).value-x| ≤ |b.value-x| := by
  induction bs generalizing a b with
  | nil => simp [bestCandidate] at *; subst b; exact le_rfl
  | cons c cs ih =>
    rw [bestCandidate]
    rcases List.mem_cons.mp hb with he|hm
    · subst b
      exact le_trans (ih (betterCandidate x a c) (betterCandidate x a c) (List.mem_cons_self)) (better_candidate_left _ _ _)
    · rcases List.mem_cons.mp hm with he|hm'
      · subst b
        exact le_trans (ih (betterCandidate x a c) (betterCandidate x a c) (List.mem_cons_self)) (better_candidate_right _ _ _)
      · exact ih _ _ (List.mem_cons_of_mem _ hm')

def finiteNearest (p : Precision) (x : ℚ) : BinaryValue :=
  bestCandidate x (latticeCandidate p x (format p).minQuantumExponent)
    ((exponentList p).map (latticeCandidate p x))

theorem finite_nearest_representable (p : Precision) (x : ℚ) : Representable p (finiteNearest p x) := by
  unfold finiteNearest
  rcases List.mem_cons.mp (best_candidate_member _ _ _) with h|h
  · rw [h]; exact lattice_candidate_representable _ _ _ ((exponent_list_mem _ _).mpr ⟨le_rfl,format_exponent_order p⟩)
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    rw [← eq]; exact lattice_candidate_representable _ _ _ he

theorem finite_nearest_optimal (p : Precision) (x : ℚ) (v : BinaryValue) (hv : Representable p v) :
    |(finiteNearest p x).value-x| ≤ |v.value-x| := by
  unfold finiteNearest
  have he := (exponent_list_mem p v.exponent).mpr ⟨hv.1,hv.2.1⟩
  have hm : latticeCandidate p x v.exponent ∈ (exponentList p).map (latticeCandidate p x) := List.mem_map.mpr ⟨_,he,rfl⟩
  exact le_trans (best_candidate_optimal _ _ _ _ (List.mem_cons_of_mem _ hm)) (lattice_candidate_optimal p x v hv)

/-- Explicit finite overflow policy: no silent saturation beyond the
largest finite magnitude. This is a conservative checked-finite policy,
not IEEE infinity generation. -/
def maxFinite (p : Precision) : ℚ := (maxMantissa p : ℚ)*quantum (format p).maxQuantumExponent

def roundFinite (p : Precision) (x : ℚ) : Option BinaryValue :=
  if |x| ≤ maxFinite p then some (finiteNearest p x) else none

theorem round_finite_sound (p : Precision) (x : ℚ) (v : BinaryValue) (h : roundFinite p x = some v) :
    Representable p v ∧ ∀ w, Representable p w → |v.value-x| ≤ |w.value-x| := by
  unfold roundFinite at h
  split at h
  next => rw [← Option.some.inj h]; exact ⟨finite_nearest_representable p x,finite_nearest_optimal p x⟩
  next => contradiction

end AxiomInfer.Numerics

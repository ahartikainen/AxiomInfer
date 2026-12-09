import AxiomInfer.Numerics.RationalInterval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- The selected exponent is explicit. This is local binary-lattice
rounding, not a proof of a hardware IEEE operation or exponent selector. -/
def nearestEven (x : ℚ) : Int :=
  let k := ⌊x⌋
  let f := x - (k : ℚ)
  if f < 1/2 then k else if 1/2 < f then k+1 else if k % 2 = 0 then k else k+1

theorem nearest_even_error (x : ℚ) : |(nearestEven x : ℚ)-x| ≤ 1/2 := by
  have hl := Int.floor_le x
  have hh := Int.lt_floor_add_one x
  unfold nearestEven
  dsimp only
  rw [abs_le]
  split
  next h => constructor <;> linarith
  next h =>
    split
    next h' => constructor <;> push_cast <;> linarith
    next h' =>
      split <;> constructor <;> push_cast <;> linarith

theorem nearest_even_tie (x : ℚ) (h : x-(⌊x⌋ : ℚ) = 1/2) : nearestEven x % 2 = 0 := by
  unfold nearestEven
  dsimp only
  rw [h]
  simp only [lt_self_iff_false, ite_false]
  split
  next he => exact he
  next he => omega

/-- IEEE binary format parameter data. Stored lattice exponents include
subnormal spacing. The format does not model NaN or infinity as reals. -/
structure BinaryFormat where
  significand : Nat
  minQuantumExponent : Int
  maxQuantumExponent : Int
  deriving Repr

def format : Precision → BinaryFormat
  | .binary32 => ⟨24, -149, 104⟩
  | .binary64 => ⟨53, -1074, 971⟩
  | .binary128 => ⟨113, -16494, 16271⟩

def quantum (e : Int) : ℚ := 2 ^ e

theorem quantum_positive (e : Int) : 0 < quantum e := by unfold quantum; exact zpow_pos (by norm_num) e

/-- A finite value in a selected binade lattice. The bounded integer is
kept exact; no host conversion, flush-to-zero, or fast-math is involved. -/
structure BinaryValue where
  mantissa : Int
  exponent : Int
  deriving Repr

def BinaryValue.value (v : BinaryValue) : ℚ := (v.mantissa : ℚ)*quantum v.exponent

def Representable (p : Precision) (v : BinaryValue) : Prop :=
  (format p).minQuantumExponent ≤ v.exponent ∧ v.exponent ≤ (format p).maxQuantumExponent ∧
  v.mantissa.natAbs < 2^(format p).significand

instance (p : Precision) (v : BinaryValue) : Decidable (Representable p v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Return none for out-of-format exponent or mantissa. An exponent
selection/renormalization policy must separately prove it chose the
correct IEEE rounding lattice; this operation certifies the local one. -/
def roundLocal (p : Precision) (e : Int) (x : ℚ) : Option BinaryValue :=
  let v : BinaryValue := ⟨nearestEven (x/quantum e), e⟩
  if Representable p v then some v else none

theorem round_local_representable (p : Precision) (e : Int) (x : ℚ) (v : BinaryValue)
    (h : roundLocal p e x = some v) : Representable p v ∧ v.exponent = e ∧
    v.mantissa = nearestEven (x/quantum e) := by
  unfold roundLocal at h
  dsimp only at h
  split at h
  next hv => rw [← Option.some.inj h]; exact ⟨hv,rfl,rfl⟩
  next => contradiction

theorem round_local_error (p : Precision) (e : Int) (x : ℚ) (v : BinaryValue)
    (h : roundLocal p e x = some v) : |v.value-x| ≤ quantum e/2 := by
  obtain ⟨_,he,hm⟩ := round_local_representable p e x v h
  have hq := quantum_positive e
  have hr := nearest_even_error (x/quantum e)
  have heq : v.value-x = ((nearestEven (x/quantum e) : ℚ)-x/quantum e)*quantum e := by
    rw [BinaryValue.value, he, hm, sub_mul, div_mul_cancel₀ _ hq.ne']
  rw [heq, abs_mul, abs_of_pos hq]
  calc
    _ ≤ (1/2 : ℚ)*quantum e := mul_le_mul_of_nonneg_right hr hq.le
    _ = _ := by ring

theorem round_local_tie_even (p : Precision) (e : Int) (x : ℚ) (v : BinaryValue)
    (h : roundLocal p e x = some v)
    (ht : x/quantum e - (⌊x/quantum e⌋ : ℚ) = 1/2) : v.mantissa % 2 = 0 := by
  rw [(round_local_representable p e x v h).2.2]
  exact nearest_even_tie _ ht

/-- The executable precision gate consumes a proved enclosure. Choosing
one of the candidate formats without such an enclosure is not certified. -/
def RatInterval.midpoint (a : RatInterval) : ℚ := (a.lo+a.hi)/2

def midpointIf (a : RatInterval) (tolerance : ℚ) : Option ℚ :=
  if a.hi-a.lo ≤ 2*tolerance then some a.midpoint else none

theorem midpoint_if_error (a : RatInterval) (x : ℝ) (tol v : ℚ)
    (hx : Contains a.real x) (h : midpointIf a tol = some v) : |(v : ℝ)-x| ≤ (tol : ℝ) := by
  unfold midpointIf at h
  split at h
  next hw =>
    rw [← Option.some.inj h, RatInterval.midpoint]
    push_cast
    have hl : (a.lo : ℝ) ≤ x := hx.1
    have hh : x ≤ (a.hi : ℝ) := hx.2
    have hw' : (a.hi : ℝ)-(a.lo : ℝ) ≤ 2*(tol : ℝ) := by exact_mod_cast hw
    rw [abs_le]
    constructor <;> linarith
  next => contradiction

end AxiomInfer.Numerics

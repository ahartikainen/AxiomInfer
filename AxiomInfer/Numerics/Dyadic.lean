import AxiomInfer.Numerics.Precision
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- Integer endpoints on a common binary fixed-point grid, spacing 2^(-p).
Arithmetic uses exact unbounded integers; this is not IEEE arithmetic. -/
structure GridInterval where
  lo : Int
  hi : Int
  ordered : lo ≤ hi
  deriving Repr

noncomputable def gridScale (p : Nat) : ℝ := 2 ^ p

noncomputable def gridValue (p : Nat) (n : Int) : ℝ := (n : ℝ) / gridScale p

theorem grid_scale_pos (p : Nat) : 0 < gridScale p := by
  unfold gridScale
  positivity

theorem grid_value_mono (p : Nat) {a b : Int} (h : a ≤ b) :
    gridValue p a ≤ gridValue p b := by
  unfold gridValue
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (grid_scale_pos p).le

theorem grid_value_strict (p : Nat) {a b : Int} (h : a < b) :
    gridValue p a < gridValue p b := by
  unfold gridValue
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (grid_scale_pos p)

noncomputable def gridEnclosure (p : Nat) (a : GridInterval) : Enclosure :=
  ⟨gridValue p a.lo, gridValue p a.hi, grid_value_mono p a.ordered⟩

/-- Executable outward rounding of exact rational endpoints, including negative values. -/
def roundDown (p : Nat) (x : ℚ) : Int := ⌊x * 2 ^ p⌋
def roundUp (p : Nat) (x : ℚ) : Int := ⌈x * 2 ^ p⌉

theorem round_down_le (p : Nat) (x : ℚ) : gridValue p (roundDown p x) ≤ (x : ℝ) := by
  rw [gridValue, div_le_iff₀ (grid_scale_pos p)]
  unfold roundDown gridScale
  exact_mod_cast Int.floor_le (x * 2 ^ p)

theorem round_up_ge (p : Nat) (x : ℚ) : (x : ℝ) ≤ gridValue p (roundUp p x) := by
  rw [gridValue, le_div_iff₀ (grid_scale_pos p)]
  unfold roundUp gridScale
  exact_mod_cast Int.le_ceil (x * 2 ^ p)

theorem round_down_error (p : Nat) (x : ℚ) :
    (x : ℝ) - gridValue p (roundDown p x) < 1 / gridScale p := by
  rw [sub_lt_iff_lt_add, gridValue, ← add_div, lt_div_iff₀ (grid_scale_pos p)]
  unfold roundDown gridScale
  have h := Int.lt_floor_add_one (x * 2 ^ p)
  rw [add_comm] at h
  exact_mod_cast h

theorem round_up_error (p : Nat) (x : ℚ) :
    gridValue p (roundUp p x) - (x : ℝ) < 1 / gridScale p := by
  rw [sub_lt_iff_lt_add, gridValue, div_lt_iff₀ (grid_scale_pos p)]
  have he : (1 / gridScale p + (x : ℝ)) * gridScale p = 1 + (x : ℝ) * gridScale p := by
    rw [add_mul, div_mul_cancel₀ _ (grid_scale_pos p).ne']
  rw [he, add_comm]
  unfold roundUp gridScale
  exact_mod_cast Int.ceil_lt_add_one (x * 2 ^ p)

def outward (p : Nat) (lo hi : ℚ) (h : lo ≤ hi) : GridInterval where
  lo := roundDown p lo
  hi := roundUp p hi
  ordered := by
    unfold roundDown roundUp
    have hh : (⌊lo * 2 ^ p⌋ : ℚ) ≤ (⌈hi * 2 ^ p⌉ : ℚ) :=
      le_trans (Int.floor_le _) (le_trans (mul_le_mul_of_nonneg_right h (by positivity)) (Int.le_ceil _))
    exact_mod_cast hh

theorem outward_sound (p : Nat) (lo hi : ℚ) (h : lo ≤ hi) (x : ℝ)
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ)) :
    Contains (gridEnclosure p (outward p lo hi h)) x :=
  ⟨le_trans (round_down_le p lo) hl, le_trans hh (round_up_ge p hi)⟩

/-- Integer comparison, independent of the shared grid precision. -/
def gridCompare (lhs rhs : GridInterval) : Decision :=
  if lhs.hi ≤ rhs.lo then .accept
  else if rhs.hi < lhs.lo then .reject
  else .ambiguous

theorem grid_accept_sound (p : Nat) (lhs rhs : GridInterval) (x y : ℝ)
    (hx : Contains (gridEnclosure p lhs) x) (hy : Contains (gridEnclosure p rhs) y)
    (h : gridCompare lhs rhs = .accept) : x ≤ y := by
  unfold gridCompare at h
  split at h
  next hab => exact le_trans hx.2 (le_trans (grid_value_mono p hab) hy.1)
  next => split at h <;> contradiction

theorem grid_reject_sound (p : Nat) (lhs rhs : GridInterval) (x y : ℝ)
    (hx : Contains (gridEnclosure p lhs) x) (hy : Contains (gridEnclosure p rhs) y)
    (h : gridCompare lhs rhs = .reject) : y < x := by
  unfold gridCompare at h
  split at h
  next => contradiction
  next =>
    split at h
    next hba => exact lt_of_le_of_lt hy.2 (lt_of_lt_of_le (grid_value_strict p hba) hx.1)
    next => contradiction

def gridSubtract (a b : GridInterval) : GridInterval :=
  ⟨a.lo - b.hi, a.hi - b.lo, sub_le_sub a.ordered b.ordered⟩

theorem grid_value_sub (p : Nat) (a b : Int) :
    gridValue p (a-b) = gridValue p a - gridValue p b := by
  simp [gridValue, sub_div]

theorem grid_subtract_sound (p : Nat) (a b : GridInterval) (x y : ℝ)
    (hx : Contains (gridEnclosure p a) x) (hy : Contains (gridEnclosure p b) y) :
    Contains (gridEnclosure p (gridSubtract a b)) (x-y) := by
  constructor
  · change gridValue p (a.lo-b.hi) ≤ x-y
    rw [grid_value_sub]
    exact sub_le_sub hx.1 hy.2
  · change x-y ≤ gridValue p (a.hi-b.lo)
    rw [grid_value_sub]
    exact sub_le_sub hx.2 hy.1

def gridClamp (a : GridInterval) : GridInterval :=
  ⟨min 0 a.lo, min 0 a.hi, min_le_min le_rfl a.ordered⟩

theorem grid_value_min_zero (p : Nat) (n : Int) :
    gridValue p (min 0 n) = min 0 (gridValue p n) := by
  have hz : gridValue p 0 = 0 := by simp [gridValue]
  by_cases h : n ≤ 0
  · rw [min_eq_right h, min_eq_right (by simpa [hz] using grid_value_mono p h)]
  · have h' : 0 ≤ n := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left h', hz, min_eq_left (by simpa [hz] using grid_value_mono p h')]

theorem grid_clamp_sound (p : Nat) (a : GridInterval) (x : ℝ)
    (hx : Contains (gridEnclosure p a) x) : Contains (gridEnclosure p (gridClamp a)) (min 0 x) := by
  constructor
  · change gridValue p (min 0 a.lo) ≤ min 0 x
    rw [grid_value_min_zero]
    exact min_le_min le_rfl hx.1
  · change min 0 x ≤ gridValue p (min 0 a.hi)
    rw [grid_value_min_zero]
    exact min_le_min le_rfl hx.2

/-- Complete executable fixed-grid log-MH decision. Ambiguity is NOT rejection;
caller must refine, preserving the original state and draw. -/
def gridMH (logU oldEnergy newEnergy : GridInterval) : Decision :=
  gridCompare logU (gridClamp (gridSubtract oldEnergy newEnergy))

theorem grid_mh_accept_sound (p : Nat) (u a b : GridInterval) (logu old new : ℝ)
    (hu : Contains (gridEnclosure p u) logu)
    (ha : Contains (gridEnclosure p a) old) (hb : Contains (gridEnclosure p b) new)
    (h : gridMH u a b = .accept) : logu ≤ min 0 (old-new) :=
  grid_accept_sound p _ _ _ _ hu (grid_clamp_sound p _ _ (grid_subtract_sound p a b old new ha hb)) h

theorem grid_mh_reject_sound (p : Nat) (u a b : GridInterval) (logu old new : ℝ)
    (hu : Contains (gridEnclosure p u) logu)
    (ha : Contains (gridEnclosure p a) old) (hb : Contains (gridEnclosure p b) new)
    (h : gridMH u a b = .reject) : min 0 (old-new) < logu :=
  grid_reject_sound p _ _ _ _ hu (grid_clamp_sound p _ _ (grid_subtract_sound p a b old new ha hb)) h

end AxiomInfer.Numerics

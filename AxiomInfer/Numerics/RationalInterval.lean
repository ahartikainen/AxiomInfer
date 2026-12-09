import AxiomInfer.Numerics.Dyadic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- Executable rational endpoints. Unlike a Real enclosure, all arithmetic
and comparisons can run in Lean. No IEEE floating-point claim is implicit. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  ordered : lo ≤ hi
  deriving Repr

def RatInterval.point (x : ℚ) : RatInterval := ⟨x, x, le_rfl⟩

noncomputable def RatInterval.real (a : RatInterval) : Enclosure :=
  ⟨a.lo, a.hi, by exact_mod_cast a.ordered⟩

def RatInterval.add (a b : RatInterval) : RatInterval :=
  ⟨a.lo+b.lo, a.hi+b.hi, add_le_add a.ordered b.ordered⟩

def RatInterval.neg (a : RatInterval) : RatInterval :=
  ⟨-a.hi, -a.lo, neg_le_neg a.ordered⟩

def RatInterval.sub (a b : RatInterval) : RatInterval := a.add b.neg

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)),
   le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
     (le_trans (le_max_left _ _) (le_max_left _ _))⟩

theorem rat_point_sound (x : ℚ) : Contains (RatInterval.point x).real (x : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem rat_add_sound (a b : RatInterval) (x y : ℝ)
    (hx : Contains a.real x) (hy : Contains b.real y) :
    Contains (a.add b).real (x+y) := by
  rcases hx with ⟨hlx, hhx⟩
  rcases hy with ⟨hly, hhy⟩
  change (↑(a.lo+b.lo) : ℝ) ≤ x+y ∧ x+y ≤ (↑(a.hi+b.hi) : ℝ)
  push_cast
  exact ⟨add_le_add hlx hly, add_le_add hhx hhy⟩

theorem rat_neg_sound (a : RatInterval) (x : ℝ) (hx : Contains a.real x) :
    Contains a.neg.real (-x) := by
  change (↑(-a.hi) : ℝ) ≤ -x ∧ -x ≤ (↑(-a.lo) : ℝ)
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem rat_sub_sound (a b : RatInterval) (x y : ℝ)
    (hx : Contains a.real x) (hy : Contains b.real y) :
    Contains (a.sub b).real (x-y) := by
  simpa only [RatInterval.sub, sub_eq_add_neg] using
    rat_add_sound a b.neg x (-y) hx (rat_neg_sound b y hy)

/-- Four-corner enclosure; proof covers every sign combination. -/
theorem corner_lower (a b c d x y : ℝ) (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y := by
  by_cases hy : 0 ≤ y
  · apply le_trans (min_le_left _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right hax hy)
    by_cases ha : 0 ≤ a
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy ha)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd (le_of_not_ge ha))
  · apply le_trans (min_le_right _ _)
    apply le_trans _ (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hy))
    by_cases hb : 0 ≤ b
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy hb)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd (le_of_not_ge hb))

theorem corner_upper (a b c d x y : ℝ) (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  by_cases hy : 0 ≤ y
  · apply le_trans (mul_le_mul_of_nonneg_right hxb hy)
    apply le_trans _ (le_max_right _ _)
    by_cases hb : 0 ≤ b
    · exact le_trans (mul_le_mul_of_nonneg_left hyd hb) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hcy (le_of_not_ge hb)) (le_max_left _ _)
  · apply le_trans (mul_le_mul_of_nonpos_right hax (le_of_not_ge hy))
    apply le_trans _ (le_max_left _ _)
    by_cases ha : 0 ≤ a
    · exact le_trans (mul_le_mul_of_nonneg_left hyd ha) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hcy (le_of_not_ge ha)) (le_max_left _ _)

theorem rat_mul_sound (a b : RatInterval) (x y : ℝ)
    (hx : Contains a.real x) (hy : Contains b.real y) : Contains (a.mul b).real (x*y) := by
  constructor
  · change (↑(min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))) : ℝ) ≤ x*y
    push_cast
    exact corner_lower _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2
  · change x*y ≤ (↑(max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) : ℝ)
    push_cast
    exact corner_upper _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2

/-- The denominator interval must be strictly positive. General division
can negate both arguments for a strictly negative denominator. Touching
zero returns none; division by zero is not a numerical approximation. -/
def RatInterval.recipPositive (a : RatInterval) : Option RatInterval :=
  if h : 0 < a.lo then
    some ⟨a.hi⁻¹, a.lo⁻¹, inv_le_inv₀ (lt_of_lt_of_le h a.ordered) h |>.2 a.ordered⟩
  else none

theorem rat_recip_positive_sound (a b : RatInterval) (x : ℝ)
    (hx : Contains a.real x) (h : a.recipPositive = some b) : Contains b.real x⁻¹ := by
  unfold RatInterval.recipPositive at h
  split at h
  next hp =>
    rw [← Option.some.inj h]
    have hp' : (0 : ℝ) < a.lo := by exact_mod_cast hp
    have hxp := lt_of_lt_of_le hp' hx.1
    have hhi := lt_of_lt_of_le hxp hx.2
    change (↑(a.hi⁻¹) : ℝ) ≤ x⁻¹ ∧ x⁻¹ ≤ (↑(a.lo⁻¹) : ℝ)
    push_cast
    exact ⟨(inv_le_inv₀ hhi hxp).2 hx.2, (inv_le_inv₀ hxp hp').2 hx.1⟩
  next => contradiction

def RatInterval.divPositive (a b : RatInterval) : Option RatInterval :=
  (b.recipPositive).map (fun c => a.mul c)

theorem rat_div_positive_sound (a b c : RatInterval) (x y : ℝ)
    (hx : Contains a.real x) (hy : Contains b.real y) (h : a.divPositive b = some c) :
    Contains c.real (x/y) := by
  unfold RatInterval.divPositive at h
  cases hr : b.recipPositive with
  | none => simp [hr] at h
  | some r =>
    simp [hr] at h
    rw [← h, div_eq_mul_inv]
    exact rat_mul_sound a r x y⁻¹ hx (rat_recip_positive_sound b r y hy hr)

/-- Re-enclose an exact rational interval on a chosen dyadic grid. -/
def RatInterval.toGrid (p : Nat) (a : RatInterval) : GridInterval :=
  outward p a.lo a.hi a.ordered

theorem rat_to_grid_sound (p : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x) : Contains (gridEnclosure p (a.toGrid p)) x :=
  outward_sound p a.lo a.hi a.ordered x hx.1 hx.2

/-- Grid points are exact rationals. This lets all arithmetic between
rounding steps be executable, then reduces denominator growth. -/
def GridInterval.toRat (p : Nat) (a : GridInterval) : RatInterval :=
  ⟨(a.lo : ℚ)/2^p, (a.hi : ℚ)/2^p,
    div_le_div_of_nonneg_right (by exact_mod_cast a.ordered) (by positivity)⟩

theorem grid_to_rat_sound (p : Nat) (a : GridInterval) (x : ℝ)
    (hx : Contains (gridEnclosure p a) x) : Contains (a.toRat p).real x := by
  change (↑((a.lo : ℚ)/2^p) : ℝ) ≤ x ∧ x ≤ (↑((a.hi : ℚ)/2^p) : ℝ)
  push_cast
  exact hx

def RatInterval.regrid (p : Nat) (a : RatInterval) : RatInterval := (a.toGrid p).toRat p

theorem rat_regrid_sound (p : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x) : Contains (a.regrid p).real x :=
  grid_to_rat_sound p _ x (rat_to_grid_sound p a x hx)

end AxiomInfer.Numerics

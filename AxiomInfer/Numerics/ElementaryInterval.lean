import AxiomInfer.Numerics.ExpInterval
import AxiomInfer.Numerics.LocalBinaryRound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
namespace AxiomInfer.Numerics

/-- Certified comparisons may be inconclusive; in that case retain the
current bracket. Finite fuel guarantees termination. -/
inductive BracketSide where
  | below | above | unknown
  deriving DecidableEq, Repr

def RatInterval.lowerHalf (a : RatInterval) : RatInterval :=
  ⟨a.lo,a.midpoint,by unfold RatInterval.midpoint; linarith [a.ordered]⟩

def RatInterval.upperHalf (a : RatInterval) : RatInterval :=
  ⟨a.midpoint,a.hi,by unfold RatInterval.midpoint; linarith [a.ordered]⟩

def bisectStep (cmp : ℚ → BracketSide) (a : RatInterval) : RatInterval :=
  match cmp a.midpoint with
  | .below => a.upperHalf
  | .above => a.lowerHalf
  | .unknown => a

def bisect (cmp : ℚ → BracketSide) : Nat → RatInterval → RatInterval
  | 0,a => a
  | n+1,a => bisect cmp n (bisectStep cmp a)

theorem bisect_step_sound (cmp : ℚ → BracketSide) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x)
    (hb : ∀ q, cmp q = .below → (q : ℝ) ≤ x)
    (ha : ∀ q, cmp q = .above → x ≤ (q : ℝ)) :
    Contains (bisectStep cmp a).real x := by
  unfold bisectStep
  split
  next h => exact ⟨hb _ h,hx.2⟩
  next h => exact ⟨hx.1,ha _ h⟩
  next => exact hx

theorem bisect_sound (cmp : ℚ → BracketSide) (n : Nat) (a : RatInterval) (x : ℝ)
    (hx : Contains a.real x)
    (hb : ∀ q, cmp q = .below → (q : ℝ) ≤ x)
    (ha : ∀ q, cmp q = .above → x ≤ (q : ℝ)) :
    Contains (bisect cmp n a).real x := by
  induction n generalizing a with
  | zero => exact hx
  | succ n ih => exact ih _ (bisect_step_sound cmp a x hx hb ha)

def RatInterval.width (a : RatInterval) : ℚ := a.hi-a.lo

theorem bisect_step_width (cmp : ℚ → BracketSide) (a : RatInterval) :
    (bisectStep cmp a).width ≤ a.width := by
  unfold bisectStep
  split <;> simp [RatInterval.width,RatInterval.upperHalf,RatInterval.lowerHalf,RatInterval.midpoint] <;> linarith [a.ordered]

theorem bisect_width (cmp : ℚ → BracketSide) (n : Nat) (a : RatInterval) :
    (bisect cmp n a).width ≤ a.width := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (ih _) (bisect_step_width cmp a)

theorem bisect_exact_width (cmp : ℚ → BracketSide) (n : Nat) (a : RatInterval)
    (h : ∀ q, cmp q ≠ .unknown) : (bisect cmp n a).width = a.width / 2^n := by
  induction n generalizing a with
  | zero => simp [bisect]
  | succ n ih =>
    rw [bisect,ih,pow_succ]
    unfold bisectStep
    split
    next => simp [RatInterval.width,RatInterval.upperHalf,RatInterval.midpoint]; ring
    next => simp [RatInterval.width,RatInterval.lowerHalf,RatInterval.midpoint]; ring
    next he => exact False.elim (h _ he)

def sqrtCompare (x q : ℚ) : BracketSide :=
  if q < 0 ∨ q*q ≤ x then .below else .above

def sqrtBracket (x : ℚ) (n : Nat) : Option RatInterval :=
  if 0 ≤ x then
    some (bisect (sqrtCompare x) n ⟨0,max 1 x,le_trans (by norm_num) (le_max_left _ _)⟩)
  else none

theorem sqrt_compare_below (x q : ℚ) (hx : 0 ≤ x)
    (h : sqrtCompare x q = .below) : (q : ℝ) ≤ Real.sqrt (x : ℝ) := by
  unfold sqrtCompare at h
  split at h
  next hc =>
    rcases hc with hneg|hsq
    · exact le_trans (by exact_mod_cast hneg.le) (Real.sqrt_nonneg _)
    · have hsq' : (q : ℝ)*(q : ℝ) ≤ (x : ℝ) := by exact_mod_cast hsq
      have hs := Real.sq_sqrt (by exact_mod_cast hx : (0 : ℝ) ≤ x)
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
  next => contradiction

theorem sqrt_compare_above (x q : ℚ) (hx : 0 ≤ x)
    (h : sqrtCompare x q = .above) : Real.sqrt (x : ℝ) ≤ (q : ℝ) := by
  unfold sqrtCompare at h
  split at h
  next => contradiction
  next hc =>
    push_neg at hc
    have hq : (0 : ℝ) ≤ q := by exact_mod_cast hc.1
    have hsq : (x : ℝ) < (q : ℝ)*(q : ℝ) := by exact_mod_cast hc.2
    have hs := Real.sq_sqrt (by exact_mod_cast hx : (0 : ℝ) ≤ x)
    nlinarith [Real.sqrt_nonneg (x : ℝ)]

theorem sqrt_bracket_sound (x : ℚ) (n : Nat) (a : RatInterval)
    (h : sqrtBracket x n = some a) : Contains a.real (Real.sqrt (x : ℝ)) := by
  unfold sqrtBracket at h
  split at h
  next hx =>
    rw [← Option.some.inj h]
    apply bisect_sound
    · constructor
      · exact Real.sqrt_nonneg _
      · change Real.sqrt (x : ℝ) ≤ (↑(max 1 x) : ℝ)
        push_cast
        by_cases h1 : (x : ℝ) ≤ 1
        · rw [max_eq_left h1]
          have hs := Real.sq_sqrt (by exact_mod_cast hx : (0 : ℝ) ≤ x)
          nlinarith [Real.sqrt_nonneg (x : ℝ)]
        · rw [max_eq_right (le_of_not_ge h1)]
          have hs := Real.sq_sqrt (by exact_mod_cast hx : (0 : ℝ) ≤ x)
          have hx' : 1 < (x : ℝ) := lt_of_not_ge h1
          nlinarith [Real.sqrt_nonneg (x : ℝ), mul_nonneg (sub_nonneg.mpr hx'.le) (show (0 : ℝ) ≤ x by exact_mod_cast hx)]
    · exact fun q => sqrt_compare_below x q hx
    · exact fun q => sqrt_compare_above x q hx
  next => contradiction

theorem sqrt_bracket_width (x : ℚ) (n : Nat) (a : RatInterval)
    (h : sqrtBracket x n = some a) : a.width = max 1 x / 2^n := by
  unfold sqrtBracket at h
  split at h
  next =>
    rw [← Option.some.inj h,bisect_exact_width]
    · simp [RatInterval.width]
    · intro q; unfold sqrtCompare; split <;> decide
  next => contradiction

def logCompare (x : ℚ) (terms parts : Nat) (q : ℚ) : BracketSide :=
  match expEnclose q terms parts with
  | none => .unknown
  | some a => if a.hi ≤ x then .below else if x ≤ a.lo then .above else .unknown

theorem log_compare_below (x q : ℚ) (terms parts : Nat) (hx : 0 < x)
    (h : logCompare x terms parts q = .below) : (q : ℝ) ≤ Real.log (x : ℝ) := by
  unfold logCompare at h
  split at h
  next => contradiction
  next a ha =>
    split at h
    next hle =>
      have hb := (exp_enclose_sound q terms parts a ha).2
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx
      change Real.exp (q : ℝ) ≤ (a.hi : ℝ) at hb
      exact (Real.le_log_iff_exp_le hx').2 (le_trans hb (by exact_mod_cast hle))
    next => split at h <;> contradiction

theorem log_compare_above (x q : ℚ) (terms parts : Nat) (hx : 0 < x)
    (h : logCompare x terms parts q = .above) : Real.log (x : ℝ) ≤ (q : ℝ) := by
  unfold logCompare at h
  split at h
  next => contradiction
  next a ha =>
    split at h
    next => contradiction
    next =>
      split at h
      next hle =>
        have hb := (exp_enclose_sound q terms parts a ha).1
        have hx' : (0 : ℝ) < x := by exact_mod_cast hx
        change (a.lo : ℝ) ≤ Real.exp (q : ℝ) at hb
        exact (Real.log_le_iff_le_exp hx').2 (le_trans (by exact_mod_cast hle) hb)
      next => contradiction

/-- Global positive-domain log bracket via log x <= x-1 and the same
inequality at the reciprocal. No claim of rapid convergence for huge x. -/
def logBracket (x : ℚ) (terms parts fuel : Nat) : Option RatInterval :=
  if h : 0 < x then
    some (bisect (logCompare x terms parts) fuel ⟨1-x⁻¹,x-1,by
      have hsq : 0 ≤ (x-1)^2 := sq_nonneg _
      have hmul : 0 ≤ (x-1)^2 / x := div_nonneg hsq h.le
      have he : (x-1)^2/x = x-2+x⁻¹ := by field_simp [h.ne']; ring
      rw [he] at hmul; linarith⟩)
  else none

theorem log_bracket_sound (x : ℚ) (terms parts fuel : Nat) (a : RatInterval)
    (h : logBracket x terms parts fuel = some a) : Contains a.real (Real.log (x : ℝ)) := by
  unfold logBracket at h
  split at h
  next hx =>
    rw [← Option.some.inj h]
    have hp : (0 : ℝ) < x := by exact_mod_cast hx
    apply bisect_sound
    · change (↑(1-x⁻¹) : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (↑(x-1) : ℝ)
      push_cast
      have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at hlow
      exact ⟨by linarith,Real.log_le_sub_one_of_pos hp⟩
    · exact fun q => log_compare_below x q terms parts hx
    · exact fun q => log_compare_above x q terms parts hx
  next => contradiction

theorem log_bracket_width (x : ℚ) (terms parts fuel : Nat) (a : RatInterval)
    (h : logBracket x terms parts fuel = some a) : a.width ≤ x-2+x⁻¹ := by
  unfold logBracket at h
  split at h
  next =>
    rw [← Option.some.inj h]
    convert bisect_width (logCompare x terms parts) fuel _ using 1
    simp [RatInterval.width]; ring
  next => contradiction

/-- Hull of two brackets (no unproved endpoint order assumption). -/
def RatInterval.hull (a b : RatInterval) : RatInterval :=
  ⟨min a.lo b.lo,max a.hi b.hi,
    le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩

theorem hull_monotone_sound (a b : RatInterval) (x y z : ℝ)
    (hx : Contains a.real x) (hy : Contains b.real y) (hl : x ≤ z) (hh : z ≤ y) :
    Contains (a.hull b).real z := by
  change (↑(min a.lo b.lo) : ℝ) ≤ z ∧ z ≤ (↑(max a.hi b.hi) : ℝ)
  push_cast
  exact ⟨le_trans (min_le_left _ _) (le_trans hx.1 hl),
    le_trans hh (le_trans hy.2 (le_max_right _ _))⟩

def sqrtInterval (a : RatInterval) (fuel : Nat) : Option RatInterval := do
  let l ← sqrtBracket a.lo fuel
  let r ← sqrtBracket a.hi fuel
  return l.hull r

theorem sqrt_interval_sound (a b : RatInterval) (fuel : Nat) (x : ℝ)
    (hx : Contains a.real x) (h : sqrtInterval a fuel = some b) :
    Contains b.real (Real.sqrt x) := by
  unfold sqrtInterval at h
  cases hl : sqrtBracket a.lo fuel with
  | none => simp [hl] at h
  | some l =>
    cases hr : sqrtBracket a.hi fuel with
    | none => simp [hl,hr] at h
    | some r =>
      simp [hl,hr] at h
      rw [← h]
      exact hull_monotone_sound l r _ _ _ (sqrt_bracket_sound _ _ _ hl)
        (sqrt_bracket_sound _ _ _ hr) (Real.sqrt_le_sqrt hx.1) (Real.sqrt_le_sqrt hx.2)

def logInterval (a : RatInterval) (terms parts fuel : Nat) : Option RatInterval := do
  let l ← logBracket a.lo terms parts fuel
  let r ← logBracket a.hi terms parts fuel
  return l.hull r

theorem log_bracket_domain (x : ℚ) (terms parts fuel : Nat) (a : RatInterval)
    (h : logBracket x terms parts fuel = some a) : 0 < x := by
  unfold logBracket at h
  split at h
  next hx => exact hx
  next => contradiction

theorem log_interval_sound (a b : RatInterval) (terms parts fuel : Nat) (x : ℝ)
    (hx : Contains a.real x) (h : logInterval a terms parts fuel = some b) :
    Contains b.real (Real.log x) := by
  unfold logInterval at h
  cases hl : logBracket a.lo terms parts fuel with
  | none => simp [hl] at h
  | some l =>
    cases hr : logBracket a.hi terms parts fuel with
    | none => simp [hl,hr] at h
    | some r =>
      simp [hl,hr] at h
      rw [← h]
      have hp : (0 : ℝ) < a.lo := by exact_mod_cast log_bracket_domain _ _ _ _ _ hl
      exact hull_monotone_sound l r _ _ _ (log_bracket_sound _ _ _ _ _ hl)
        (log_bracket_sound _ _ _ _ _ hr) (Real.log_le_log hp hx.1)
        (Real.log_le_log (lt_of_lt_of_le hp hx.1) hx.2)

end AxiomInfer.Numerics

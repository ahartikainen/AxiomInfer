import AxiomInfer.Numerics.RationalInterval
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- Executable Taylor polynomial (terms 0 through n-1). -/
def expPoly (x : ℚ) : Nat → ℚ
  | 0 => 0
  | n+1 => expPoly x n + x^n / n.factorial

theorem exp_poly_cast (x : ℚ) (n : Nat) :
    (expPoly x n : ℝ) = ∑ m ∈ Finset.range n, (x : ℝ)^m / m.factorial := by
  induction n with
  | zero => simp [expPoly]
  | succ n ih => rw [expPoly, Finset.sum_range_succ]; push_cast; rw [ih]

/-- Exact rational remainder bound from Mathlib's real exponential theorem. -/
def expRemainder (x : ℚ) (n : Nat) : ℚ := |x|^n * ((n+1 : Nat) : ℚ) / ((n.factorial : ℚ)*n)

def expSmall (x : ℚ) (n : Nat) : Option RatInterval :=
  if h : 0 < n ∧ |x| ≤ 1 then
    some ⟨expPoly x n - expRemainder x n, expPoly x n + expRemainder x n, by
      have hr : 0 ≤ expRemainder x n := by unfold expRemainder; positivity
      linarith⟩
  else none

theorem exp_small_sound (x : ℚ) (n : Nat) (a : RatInterval)
    (h : expSmall x n = some a) : Contains a.real (Real.exp (x : ℝ)) := by
  unfold expSmall at h
  split at h
  next hc =>
    rw [← Option.some.inj h]
    have hx : |(x : ℝ)| ≤ 1 := by exact_mod_cast hc.2
    have hb := Real.exp_bound hx hc.1
    rw [← exp_poly_cast x n] at hb
    have hr : (expRemainder x n : ℝ) = |(x : ℝ)|^n * ((n.succ : ℝ) / ((n.factorial : ℝ)*n)) := by
      unfold expRemainder
      push_cast
      ring
    change (↑(expPoly x n - expRemainder x n) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ (↑(expPoly x n + expRemainder x n) : ℝ)
    push_cast
    rw [hr]
    rcases abs_le.mp hb with ⟨hl, hh⟩
    constructor <;> linarith
  next => contradiction

def RatInterval.powNat (a : RatInterval) : Nat → RatInterval
  | 0 => RatInterval.point 1
  | n+1 => (a.powNat n).mul a

theorem rat_pow_sound (a : RatInterval) (x : ℝ) (n : Nat)
    (hx : Contains a.real x) : Contains (a.powNat n).real (x^n) := by
  induction n with
  | zero => simpa [RatInterval.powNat] using rat_point_sound 1
  | succ n ih => rw [RatInterval.powNat, pow_succ]; exact rat_mul_sound _ _ _ _ ih hx

/-- Range reduction x/m followed by m-th power. The caller chooses both
budgets explicitly; inadmissible inputs fail, never silently approximate. -/
def expEnclose (x : ℚ) (terms parts : Nat) : Option RatInterval :=
  if parts = 0 then none else (expSmall (x / parts) terms).map (fun a => a.powNat parts)

theorem exp_enclose_sound (x : ℚ) (terms parts : Nat) (a : RatInterval)
    (h : expEnclose x terms parts = some a) : Contains a.real (Real.exp (x : ℝ)) := by
  unfold expEnclose at h
  split at h
  next => contradiction
  next hp =>
    cases he : expSmall (x / parts) terms with
    | none => simp [he] at h
    | some b =>
      simp [he] at h
      rw [← h]
      have hb := rat_pow_sound b _ parts (exp_small_sound _ _ b he)
      push_cast at hb
      rw [← Real.exp_nat_mul] at hb
      have hn : (parts : ℝ) ≠ 0 := by exact_mod_cast hp
      have hh : (parts : ℝ) * ((x : ℝ) / parts) = (x : ℝ) := by field_simp
      rwa [hh] at hb

end AxiomInfer.Numerics

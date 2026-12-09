import AxiomInfer.Numerics.RationalInterval
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace AxiomInfer.RMHMC

open AxiomInfer.Numerics

/-- A posteriori scalar residual certificate for a known fixed point.
The contract can be applied on any domain on which the stated contraction
holds between the iterate and root. It does NOT prove existence. -/
theorem fixed_point_residual_bound (F : ℝ → ℝ) (x root c r : ℝ)
    (hc : 0 ≤ c ∧ c < 1) (hf : F root = root)
    (hcontract : |F x-F root| ≤ c*|x-root|) (hresidual : |x-F x| ≤ r) :
    |x-root| ≤ r/(1-c) := by
  have ht : |x-root| ≤ |x-F x|+|F x-root| := by
    have he : x-root = (x-F x)+(F x-root) := by ring
    nth_rw 1 [he]
    exact abs_add_le _ _
  rw [hf] at hcontract
  have hh : |x-root| ≤ r+c*|x-root| := le_trans ht (add_le_add hresidual hcontract)
  apply (le_div_iff₀ (by linarith : 0 < 1-c)).2
  linarith

theorem contraction_fixed_point_unique (F : ℝ → ℝ) (a b c : ℝ)
    (hc : 0 ≤ c ∧ c < 1) (ha : F a = a) (hb : F b = b)
    (hcontract : |F a-F b| ≤ c*|a-b|) : a = b := by
  have h := fixed_point_residual_bound F a b c 0 hc hb hcontract (by simp [ha])
  have he : |a-b| = 0 := le_antisymm (by simpa using h) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

/-- Fixed iteration budget for a rational approximate solver. A separate
residual certificate is mandatory before using its result. -/
def fixedIter (F : ℚ → ℚ) : Nat → ℚ → ℚ
  | 0,x => x
  | n+1,x => F (fixedIter F n x)

def residualRadius (x : ℚ) (a : RatInterval) : ℚ := max |x-a.lo| |x-a.hi|

theorem residual_radius_nonneg (x : ℚ) (a : RatInterval) : 0 ≤ residualRadius x a :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem residual_radius_sound (x : ℚ) (a : RatInterval) (y : ℝ) (hy : Contains a.real y) :
    |(x : ℝ)-y| ≤ (residualRadius x a : ℝ) := by
  have hl : (a.lo : ℝ) ≤ y := hy.1
  have hh : y ≤ (a.hi : ℝ) := hy.2
  unfold residualRadius
  push_cast
  rw [abs_le]
  constructor
  · have hb := le_trans (neg_abs_le ((x : ℝ)-(a.hi : ℝ))) (sub_le_sub_left hh _)
    exact le_trans (neg_le_neg (le_max_right _ _)) hb
  · have hb := le_trans (sub_le_sub_left hl _) (le_abs_self ((x : ℝ)-(a.lo : ℝ)))
    exact le_trans hb (le_max_left _ _)

def rootEnclosure (x c : ℚ) (fx : RatInterval) : Option RatInterval :=
  if hc : 0 ≤ c ∧ c < 1 then
    let r := residualRadius x fx/(1-c)
    some ⟨x-r,x+r,by
      have hr : 0 ≤ r := div_nonneg (residual_radius_nonneg x fx) (sub_nonneg.mpr hc.2.le)
      linarith⟩
  else none

theorem root_enclosure_sound (F : ℝ → ℝ) (root : ℝ) (x c : ℚ) (fx out : RatInterval)
    (hf : F root = root) (hcontract : |F (x : ℝ)-F root| ≤ (c : ℝ)*|(x : ℝ)-root|)
    (hfx : Contains fx.real (F (x : ℝ))) (ho : rootEnclosure x c fx = some out) : Contains out.real root := by
  unfold rootEnclosure at ho
  split at ho
  next hc =>
    rw [← Option.some.inj ho]
    have hc' : 0 ≤ (c : ℝ) ∧ (c : ℝ) < 1 := ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
    have hb := fixed_point_residual_bound F (x : ℝ) root (c : ℝ) (residualRadius x fx : ℝ)
      hc' hf hcontract (residual_radius_sound x fx _ hfx)
    change (↑(x-residualRadius x fx/(1-c)) : ℝ) ≤ root ∧ root ≤ (↑(x+residualRadius x fx/(1-c)) : ℝ)
    push_cast
    obtain ⟨hl,hh⟩ := abs_le.mp hb
    constructor <;> linarith
  next => contradiction

end AxiomInfer.RMHMC

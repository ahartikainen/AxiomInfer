import AxiomInfer.Probability.RealCategorical
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Probability AxiomInfer.Numerics MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Convergence of both endpoints, in addition to the separate soundness
contract. An interval oracle may be sound but never informative. -/
def ResamplingTightens (b : Nat → RatInterval) (x : ℝ) : Prop :=
  Tendsto (fun p => ((b p).lo : ℝ)) atTop (𝓝 x) ∧ Tendsto (fun p => ((b p).hi : ℝ)) atTop (𝓝 x)

theorem dyadic_gap_tends_zero : Tendsto (fun p : Nat => 1 / gridScale p) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
  simpa only [gridScale,one_div,inv_pow] using h

/-- Increasing the actual outward dyadic rounding precision preserves
endpoint convergence; it is not necessary to assume exact prefix sums. -/
theorem regrid_tightens (b : Nat → RatInterval) (x : ℝ) (h : ResamplingTightens b x) :
    ResamplingTightens (fun p => (b p).regrid p) x := by
  have hlo (p : Nat) : ((b p).regrid p).lo = ((roundDown p (b p).lo : ℤ) : ℚ) / 2^p := rfl
  have hhi (p : Nat) : ((b p).regrid p).hi = ((roundUp p (b p).hi : ℤ) : ℚ) / 2^p := rfl
  have hl (p : Nat) : (((b p).regrid p).lo : ℝ) = gridValue p (roundDown p (b p).lo) := by
    rw [hlo]; simp [gridValue,gridScale]
  have hu (p : Nat) : (((b p).regrid p).hi : ℝ) = gridValue p (roundUp p (b p).hi) := by
    rw [hhi]; simp [gridValue,gridScale]
  constructor
  · have hm : Tendsto (fun p => ((b p).lo : ℝ)-1/gridScale p) atTop (𝓝 x) := by
      simpa using h.1.sub dyadic_gap_tends_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hm h.1
    · intro p; dsimp only; rw [hl]; linarith [round_down_error p (b p).lo]
    · intro p; dsimp only; rw [hl]; exact round_down_le p (b p).lo
  · have hm : Tendsto (fun p => ((b p).hi : ℝ)+1/gridScale p) atTop (𝓝 x) := by
      simpa using h.2.add dyadic_gap_tends_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le h.2 hm
    · intro p; dsimp only; rw [hu]; exact round_up_ge p (b p).hi
    · intro p; dsimp only; rw [hu]; linarith [round_up_error p (b p).hi]

theorem resampling_product_tightens (a b : Nat → RatInterval) (x y : ℝ)
    (ha : ResamplingTightens a x) (hb : ResamplingTightens b y) :
    ResamplingTightens (fun p => (a p).mul (b p)) (x*y) := by
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  constructor
  · simpa only [RatInterval.mul,Rat.cast_min,Rat.cast_mul,min_self] using ((al.mul bl).min (al.mul bu)).min ((au.mul bl).min (au.mul bu))
  · simpa only [RatInterval.mul,Rat.cast_max,Rat.cast_mul,max_self] using ((al.mul bl).max (al.mul bu)).max ((au.mul bl).max (au.mul bu))

theorem resampling_prefix_tightens (b : Nat → Nat → RatInterval) (w : Nat → ℝ)
    (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i)) (k : Nat) :
    ResamplingTightens (fun p => boxPrefix p (b p) k) (realPrefix w k) := by
  induction k with
  | zero => simp [ResamplingTightens,boxPrefix,realPrefix,RatInterval.point]
  | succ k ih =>
    rw [real_prefix_succ]
    apply regrid_tightens
    constructor
    · simpa only [RatInterval.add,Rat.cast_add] using ih.1.add (hb k).1
    · simpa only [RatInterval.add,Rat.cast_add] using ih.2.add (hb k).2

/-- Every strictly interior cell eventually resolves in the existing
rounded prefix selector. No change of the original uniform is needed. -/
theorem real_resampling_eventually (b : Nat → Nat → RatInterval) (w : Nat → ℝ) (n j : Nat)
    (u : Nat → RatInterval) (r : ℝ) (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i))
    (hu : ResamplingTightens u r) (hj : j < n)
    (hl : realPrefix w j < r * realPrefix w n) (hh : r * realPrefix w n < realPrefix w (j+1)) :
    ∀ᶠ p in atTop, (boxRealSelect p (b p) n (u p)).isSome = true := by
  have hr := resampling_product_tightens u (fun p => boxPrefix p (b p) n) r (realPrefix w n) hu
    (resampling_prefix_tightens b w hb n)
  filter_upwards [(resampling_prefix_tightens b w hb j).2.eventually_lt hr.1 hl,
    hr.2.eventually_lt (resampling_prefix_tightens b w hb (j+1)).1 hh] with p h₁ h₂
  have hc : (boxPrefix p (b p) j).hi ≤ ((u p).mul (boxPrefix p (b p) n)).lo ∧
      ((u p).mul (boxPrefix p (b p) n)).hi < (boxPrefix p (b p) (j+1)).lo :=
    ⟨by exact_mod_cast h₁.le,by exact_mod_cast h₂⟩
  cases hs : boxRealSelect p (b p) n (u p) with
  | some a => simp
  | none =>
    have he := List.find?_eq_none.mp hs j (List.mem_range.mpr hj)
    exact False.elim (by simpa [hc] using he)

/-- The finite or countable collection of all exact prefix equalities
has measure zero under the continuous resampling source. -/
theorem resampling_prefix_no_tie (w : Nat → ℝ) (n : Nat) (ht : 0 < realPrefix w n) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ico 0 1)), ∀ j : Nat, r * realPrefix w n ≠ realPrefix w j := by
  apply ae_all_iff.mpr
  intro j
  have hn : ((volume : Measure ℝ).restrict (Ico 0 1)) {realPrefix w j / realPrefix w n} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  have hne : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ico 0 1)), r ∉ ({realPrefix w j / realPrefix w n} : Set ℝ) :=
    ae_iff.mpr (by simpa using hn)
  filter_upwards [hne] with r hr he
  exact hr ((eq_div_iff ht.ne').mpr he)

/-- Conditional almost-sure completion of the actual categorical
resampling arithmetic. This requires positive total weight; exact
extinction is a different branch and requires a zero certificate. -/
theorem real_resampling_ae (b : Nat → Nat → RatInterval) (w : Nat → ℝ) (n : Nat)
    (u : ℝ → Nat → RatInterval) (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i))
    (ht : 0 < realPrefix w n)
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ico 0 1)), ResamplingTightens (u r) r) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ico 0 1)),
      ∀ᶠ p in atTop, (boxRealSelect p (b p) n (u r p)).isSome = true := by
  have hvalid : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ico 0 1)), r ∈ Ico 0 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [hu,hvalid,resampling_prefix_no_tie w n ht] with r hr hv hne
  obtain ⟨j,hj,hc⟩ := real_cell_exists w (r*realPrefix w n) (mul_nonneg hv.1 ht.le) n (by simpa using mul_lt_mul_of_pos_right hv.2 ht)
  exact real_resampling_eventually b w n j (u r) r hb hr hj (lt_of_le_of_ne hc.1 (Ne.symm (hne j))) hc.2

end AxiomInfer.SMC

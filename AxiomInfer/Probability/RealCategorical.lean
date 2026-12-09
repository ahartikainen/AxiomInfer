import AxiomInfer.Numerics.VectorInterval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
namespace AxiomInfer.Probability

open AxiomInfer.Numerics MeasureTheory
open scoped BigOperators ENNReal

/-- Prefix masses, with no quantization of the ideal weights. -/
noncomputable def realPrefix (w : Nat → ℝ) (k : Nat) : ℝ := ∑ i ∈ Finset.range k, w i

theorem real_prefix_succ (w : Nat → ℝ) (k : Nat) : realPrefix w (k+1) = realPrefix w k + w k :=
  Finset.sum_range_succ w k

theorem real_prefix_mono (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) : Monotone (realPrefix w) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hij) (fun k _ _ => hw k)

theorem real_prefix_nonneg (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (k : Nat) : 0 ≤ realPrefix w k :=
  Finset.sum_nonneg (fun i _ => hw i)

/-- Half-open cells make zero-weight entries impossible and specify a
unique boundary convention even when a finite uniform is exactly tied. -/
def RealCell (w : Nat → ℝ) (r : ℝ) (j : Nat) : Prop :=
  realPrefix w j ≤ r ∧ r < realPrefix w (j+1)

theorem real_cell_unique (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℝ) (i j : Nat)
    (hi : RealCell w r i) (hj : RealCell w r j) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (not_lt_of_ge (le_trans (real_prefix_mono w hw hlt) hj.1)) hi.2
  · exact (not_lt_of_ge (le_trans (real_prefix_mono w hw hgt) hi.1)) hj.2

theorem real_cell_exists (w : Nat → ℝ) (r : ℝ) (hr : 0 ≤ r) (n : Nat)
    (ht : r < realPrefix w n) : ∃ j < n, RealCell w r j := by
  induction n with
  | zero => simp [realPrefix] at ht; linarith
  | succ n ih =>
    by_cases h : r < realPrefix w n
    · obtain ⟨j,hj,hc⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hc⟩
    · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt h, ht⟩

noncomputable def realSelect (w : Nat → ℝ) (n : Nat) (r : ℝ) : Option Nat := by
  classical
  exact (List.range n).find? (fun j => decide (RealCell w r j))

theorem real_select_sound (w : Nat → ℝ) (n : Nat) (r : ℝ) (j : Nat)
    (h : realSelect w n r = some j) : j < n ∧ RealCell w r j := by
  classical
  change (List.range n).find? (fun k => decide (RealCell w r k)) = some j at h
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), of_decide_eq_true (List.find?_some (p := fun k => decide (RealCell w r k)) h)⟩

theorem real_select_total (w : Nat → ℝ) (n : Nat) (r : ℝ) (hr : 0 ≤ r) (ht : r < realPrefix w n) :
    ∃ j, realSelect w n r = some j := by
  classical
  cases h : realSelect w n r with
  | some j => exact ⟨j,rfl⟩
  | none =>
    obtain ⟨j,hj,hc⟩ := real_cell_exists w r hr n ht
    have hn := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
    exact False.elim (hn (decide_eq_true hc))

theorem real_select_cell_iff (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (n j : Nat) (r : ℝ)
    (hj : j < n) : realSelect w n r = some j ↔ RealCell w r j := by
  constructor
  · intro h; exact (real_select_sound w n r j h).2
  · intro hc
    have h0 := le_trans (real_prefix_nonneg w hw j) hc.1
    have ht := lt_of_lt_of_le hc.2 (real_prefix_mono w hw hj)
    obtain ⟨k,hk⟩ := real_select_total w n r h0 ht
    have he := real_cell_unique w hw r k j (real_select_sound w n r k hk).2 hc
    simpa [he] using hk

/-- The probability of a cell for a continuous uniform on [0,1) equals
its normalized real weight. No assumption of exact rational weights. -/
theorem real_select_uniform_mass (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i) (n j : Nat)
    (hn : 0 < realPrefix w n) (hj : j < n) :
    (volume : Measure ℝ) {u | 0 ≤ u ∧ u < 1 ∧ realSelect w n (u * realPrefix w n) = some j} =
      ENNReal.ofReal (w j / realPrefix w n) := by
  have he : {u : ℝ | 0 ≤ u ∧ u < 1 ∧ realSelect w n (u * realPrefix w n) = some j} =
      Set.Ico (realPrefix w j / realPrefix w n) (realPrefix w (j+1) / realPrefix w n) := by
    ext u
    change (0 ≤ u ∧ u < 1 ∧ realSelect w n (u * realPrefix w n) = some j) ↔ _
    rw [real_select_cell_iff w hw n j _ hj]
    change (0 ≤ u ∧ u < 1 ∧ (realPrefix w j ≤ u * realPrefix w n ∧ u * realPrefix w n < realPrefix w (j+1))) ↔ _
    rw [Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn]
    constructor
    · exact fun h => h.2.2
    · intro h
      have hlo : 0 ≤ u*realPrefix w n := le_trans (real_prefix_nonneg w hw j) h.1
      have hhi : u*realPrefix w n < realPrefix w n := lt_of_lt_of_le h.2 (real_prefix_mono w hw hj)
      refine ⟨nonneg_of_mul_nonneg_left hlo hn, ?_, h⟩
      by_contra hn'
      have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hn') hn.le
      simp only [one_mul] at hm
      linarith
  rw [he, Real.volume_Ico, ← sub_div, real_prefix_succ]
  ring_nf

/-- Certified executable prefix arithmetic, rounded outwards at every step. -/
def boxPrefix (p : Nat) (w : Nat → RatInterval) : Nat → RatInterval
  | 0 => RatInterval.point 0
  | k+1 => ((boxPrefix p w k).add (w k)).regrid p

theorem box_prefix_sound (p : Nat) (b : Nat → RatInterval) (w : Nat → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (k : Nat) : Contains (boxPrefix p b k).real (realPrefix w k) := by
  induction k with
  | zero => simpa [boxPrefix,realPrefix] using rat_point_sound 0
  | succ k ih =>
    rw [boxPrefix, real_prefix_succ]
    exact rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ ih (hb k))

/-- The same uniform enclosure is used on every refinement. Failure is
not a zero-weight selection, acceptance, or rejection. -/
def boxRealSelect (p : Nat) (b : Nat → RatInterval) (n : Nat) (u : RatInterval) : Option Nat :=
  let r := u.mul (boxPrefix p b n)
  (List.range n).find? (fun j => decide ((boxPrefix p b j).hi ≤ r.lo ∧ r.hi < (boxPrefix p b (j+1)).lo))

theorem box_real_select_sound (p : Nat) (b : Nat → RatInterval) (w : Nat → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (hw : ∀ i, 0 ≤ w i) (n : Nat) (u : RatInterval) (ur : ℝ)
    (hu : Contains u.real ur) (j : Nat) (h : boxRealSelect p b n u = some j) :
    realSelect w n (ur * realPrefix w n) = some j := by
  have hj : j < n := List.mem_range.mp (List.mem_of_find?_eq_some h)
  have hc : (boxPrefix p b j).hi ≤ (u.mul (boxPrefix p b n)).lo ∧
      (u.mul (boxPrefix p b n)).hi < (boxPrefix p b (j+1)).lo := of_decide_eq_true (List.find?_some (p := fun k => decide ((boxPrefix p b k).hi ≤ (u.mul (boxPrefix p b n)).lo ∧ (u.mul (boxPrefix p b n)).hi < (boxPrefix p b (k+1)).lo)) h)
  have hr := rat_mul_sound _ _ _ _ hu (box_prefix_sound p b w hb n)
  have hl := box_prefix_sound p b w hb j
  have hh := box_prefix_sound p b w hb (j+1)
  apply (real_select_cell_iff w hw n j _ hj).2
  exact ⟨hl.2.trans ((show (↑(boxPrefix p b j).hi : ℝ) ≤ ↑(u.mul (boxPrefix p b n)).lo by exact_mod_cast hc.1).trans hr.1),
    hr.2.trans_lt ((show (↑(u.mul (boxPrefix p b n)).hi : ℝ) < ↑(boxPrefix p b (j+1)).lo by exact_mod_cast hc.2).trans_le hh.1)⟩

end AxiomInfer.Probability

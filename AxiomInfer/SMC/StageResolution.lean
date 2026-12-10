import AxiomInfer.SMC.ContinuousNumericalRun
import AxiomInfer.SMC.ResamplingResolution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics AxiomInfer.Probability Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

theorem vector_sum_tightens (n : Nat) (b : Nat → Fin n → RatInterval) (w : Fin n → ℝ)
    (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i)) :
    ResamplingTightens (fun p => vectorSum p n (b p)) (∑ i,w i) := by
  induction n with
  | zero => simp [ResamplingTightens,vectorSum,RatInterval.point]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun p i => b p i.succ) (fun i => w i.succ) (fun i => hb i.succ)
    apply regrid_tightens
    constructor
    · simpa only [RatInterval.add,Rat.cast_add] using (hb 0).1.add ht.1
    · simpa only [RatInterval.add,Rat.cast_add] using (hb 0).2.add ht.2

/-- The nonzero population size makes division exact-rational and
unconditionally available, even when the evidence itself is zero. -/
theorem box_mean_exact_denominator (n : Nat) (hn : 0 < n) (p : Nat) (b : Fin n → RatInterval) :
    Variational.boxMean p n b = some ((vectorSum p n b).mul (RatInterval.point (n : ℚ)⁻¹)) := by
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  simp [Variational.boxMean,hn.ne',RatInterval.divPositive,RatInterval.recipPositive,RatInterval.point,hq]

theorem box_mean_tightens {n : Nat} (hn : 0 < n) (b : Nat → Fin n → RatInterval) (w : Fin n → ℝ)
    (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i)) :
    ∃ a : Nat → RatInterval, (∀ p, Variational.boxMean p n (b p) = some (a p)) ∧
      ResamplingTightens a ((∑ i,w i)/(n : ℝ)) := by
  refine ⟨fun p => (vectorSum p n (b p)).mul (RatInterval.point (n : ℚ)⁻¹), fun p => box_mean_exact_denominator n hn p (b p),?_⟩
  have hc : ResamplingTightens (fun _ => RatInterval.point (n : ℚ)⁻¹) ((n : ℝ)⁻¹) := by
    simp [ResamplingTightens,RatInterval.point]
  simpa only [div_eq_mul_inv] using resampling_product_tightens _ _ _ _ (vector_sum_tightens n b w hb) hc

theorem positive_weight_eventually (a : Nat → RatInterval) (x : ℝ) (ha : ResamplingTightens a x) (hx : 0 < x) :
    ∀ᶠ p in atTop, weightStatus (a p) = .positive := by
  filter_upwards [tendsto_const_nhds.eventually_lt ha.1 hx] with p hp
  have hlo : (0 : ℚ) < (a p).lo := by exact_mod_cast hp
  have hhi : 0 < (a p).hi := hlo.trans_le (a p).ordered
  simp [weightStatus,hlo,not_le_of_gt hhi]

/-- A zero-containing interval with strictly positive upper bound never
certifies extinction, regardless of how small its width becomes. -/
theorem zero_weight_unresolved (a : RatInterval) (hl : a.lo ≤ 0) (hh : 0 < a.hi) :
    weightStatus a = .unresolved := by simp [weightStatus,not_le_of_gt hh,not_lt_of_ge hl]

theorem finite_resampling_eventually {n : Nat} (b : Nat → Fin n → RatInterval) (w : Fin n → ℝ)
    (u : Nat → RatInterval) (r : ℝ) (j : Fin n)
    (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i)) (hu : ResamplingTightens u r)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ p i, Contains (b p i).real (w i)) (hr : ∀ p, Contains (u p).real r)
    (hl : realPrefix (extendReal w) j.val < r * realPrefix (extendReal w) n)
    (hh : r * realPrefix (extendReal w) n < realPrefix (extendReal w) (j.val+1)) :
    ∀ᶠ p in atTop, boxFiniteSelect p (b p) (u p) = some j := by
  have hB (i : Nat) : ResamplingTightens (fun p => extendBox (b p) i) (extendReal w i) := by
    by_cases hi : i < n
    · simpa [extendBox,extendReal,hi] using hb ⟨i,hi⟩
    · simp [extendBox,extendReal,hi,ResamplingTightens,RatInterval.point]
  have he := real_resampling_eventually (fun p => extendBox (b p)) (extendReal w) n j.val u r hB hu j.isLt hl hh
  have hj : idealFiniteSelect w r = some j := (ideal_finite_select_iff w r j).mpr
    ((real_select_cell_iff _ (extend_real_nonneg w hw) n j.val _ j.isLt).mpr ⟨hl.le,hh⟩)
  filter_upwards [he] with p hp
  cases hsel : boxRealSelect p (extendBox (b p)) n (u p) with
  | none => simp [hsel] at hp
  | some k =>
    have hk : k < n := List.mem_range.mp (List.mem_of_find?_eq_some hsel)
    have hsome : boxFiniteSelect p (b p) (u p) = some ⟨k,hk⟩ := by simp [boxFiniteSelect,hsel,natToFin,hk]
    have hi := box_finite_select_sound p (b p) w (hs p) hw (u p) r (hr p) ⟨k,hk⟩ hsome
    rw [hj] at hi
    exact hsome.trans hi.symm

/-- Full positive stage progress, conditional on eventual mutation
success on the exact selected ancestors. No redraw or fallback occurs.
This covers all lanes at a common precision, not just individual cells. -/
theorem continuous_stage_eventually {B : Type*} {n : Nat} (hn : 0 < n)
    (b u : Nat → Fin n → RatInterval) (w r : Fin n → ℝ) (anc : Fin n → Fin n)
    (mutate : Nat → Fin n → Fin n → Option B)
    (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i))
    (hu : ∀ j, ResamplingTightens (fun p => u p j) (r j))
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i,w i)
    (hs : ∀ p i, Contains (b p i).real (w i)) (hr : ∀ p j, Contains (u p j).real (r j))
    (hl : ∀ j, realPrefix (extendReal w) (anc j).val < r j * realPrefix (extendReal w) n)
    (hh : ∀ j, r j * realPrefix (extendReal w) n < realPrefix (extendReal w) ((anc j).val+1))
    (hm : ∀ j, ∀ᶠ p in atTop, (mutate p j (anc j)).isSome = true) :
    ∀ᶠ p in atTop, ∃ out, continuousStageBox p (b p) (u p) (mutate p) = some (some out) := by
  obtain ⟨factor,hfactor,htight⟩ := box_mean_tightens hn b w hb
  have hf := positive_weight_eventually factor _ htight (div_pos ht (by exact_mod_cast hn))
  have hanc : ∀ j, ∀ᶠ p in atTop, boxFiniteSelect p (b p) (u p j) = some (anc j) :=
    fun j => finite_resampling_eventually b w (fun p => u p j) (r j) (anc j) hb (hu j) hw hs (fun p => hr p j) (hl j) (hh j)
  filter_upwards [hf,Filter.eventually_all.mpr hanc,Filter.eventually_all.mpr hm] with p hpos hsel hmut
  have hga := (HMC.gather_options_some (fun j => boxFiniteSelect p (b p) (u p j)) anc).mpr hsel
  have he (j : Fin n) : ∃ v, mutate p j (anc j) = some v := by
    cases h : mutate p j (anc j) with
    | none =>
      have hf := hmut j
      simp [h] at hf
    | some v => exact ⟨v,rfl⟩
  choose out hout using he
  have hgo := (HMC.gather_options_some (fun j => mutate p j (anc j)) out).mpr hout
  exact ⟨(out,factor p),by simp [continuousStageBox,hfactor p,hpos,hga,hgo]⟩

end AxiomInfer.SMC

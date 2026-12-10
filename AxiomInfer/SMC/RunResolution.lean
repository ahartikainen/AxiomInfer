import AxiomInfer.SMC.StageResolution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics AxiomInfer.Probability Filter
open scoped BigOperators Topology

variable {B X : Type*} {n : Nat}

/-- For an exact zero stage, an actual zero upper bound is necessary for
certified extinction. No mutation or new source draw is performed. -/
theorem continuous_extinction_eventually (hn : 0 < n)
    (b : Nat → ContinuousBoxInput B n) (a : Nat → ContinuousBoxState B n)
    (hz : ∀ᶠ p in atTop, (vectorSum p n ((b p).weights (a p).1)).hi ≤ 0) :
    ∀ᶠ p in atTop, continuousBoxUpdate p (b p) (a p) = some none := by
  filter_upwards [hz] with p hp
  rw [continuousBoxUpdate,continuousStageBox,box_mean_exact_denominator n hn]
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  have hmul : ((vectorSum p n ((b p).weights (a p).1)).mul (RatInterval.point (n : ℚ)⁻¹)).hi ≤ 0 := by
    have hl := (vectorSum p n ((b p).weights (a p).1)).ordered.trans hp
    simp only [RatInterval.mul,RatInterval.point,max_le_iff]
    exact ⟨⟨mul_nonpos_of_nonpos_of_nonneg hl (inv_nonneg.mpr hq.le),mul_nonpos_of_nonpos_of_nonneg hl (inv_nonneg.mpr hq.le)⟩,
      ⟨mul_nonpos_of_nonpos_of_nonneg hp (inv_nonneg.mpr hq.le),mul_nonpos_of_nonpos_of_nonneg hp (inv_nonneg.mpr hq.le)⟩⟩
  simp [weightStatus,hmul]

/-- Positive-stage progress with a specific sequence of output population
boxes. Sound endpoint convergence, strict cells and successful mutation
are sufficient to derive the actual computed next state. -/
theorem continuous_update_eventually {n : Nat} (hn : 0 < n)
    (b : Nat → ContinuousBoxInput B n) (a : Nat → ContinuousBoxState B n)
    (w r : Fin n → ℝ) (anc : Fin n → Fin n) (pop : Nat → Fin n → B)
    (hb : ∀ i, ResamplingTightens (fun p => (b p).weights (a p).1 i) (w i))
    (hu : ∀ j, ResamplingTightens (fun p => (b p).uniforms j) (r j))
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i,w i)
    (hs : ∀ p i, Contains ((b p).weights (a p).1 i).real (w i))
    (hr : ∀ p j, Contains ((b p).uniforms j).real (r j))
    (hl : ∀ j, realPrefix (extendReal w) (anc j).val < r j * realPrefix (extendReal w) n)
    (hh : ∀ j, r j * realPrefix (extendReal w) n < realPrefix (extendReal w) ((anc j).val+1))
    (hm : ∀ j, ∀ᶠ p in atTop, (b p).mutate (a p).1 j (anc j) = some (pop p j)) :
    ∃ next : Nat → ContinuousBoxState B n,
      (∀ᶠ p in atTop, continuousBoxUpdate p (b p) (a p) = some (some (next p))) ∧
      (∀ p, (next p).1 = pop p) ∧
      (∀ e : ℝ, ResamplingTightens (fun p => (a p).2) e →
        ResamplingTightens (fun p => (next p).2) (e*((∑ i,w i)/(n : ℝ)))) := by
  obtain ⟨factor,hfactor,htight⟩ := box_mean_tightens hn (fun p => (b p).weights (a p).1) w hb
  have hf := positive_weight_eventually factor _ htight (div_pos ht (by exact_mod_cast hn))
  have hanc : ∀ j, ∀ᶠ p in atTop, boxFiniteSelect p ((b p).weights (a p).1) ((b p).uniforms j) = some (anc j) :=
    fun j => finite_resampling_eventually (fun p => (b p).weights (a p).1) w (fun p => (b p).uniforms j) (r j) (anc j) hb (hu j) hw hs (fun p => hr p j) (hl j) (hh j)
  refine ⟨fun p => (pop p,(a p).2.mul (factor p)),?_,fun _ => rfl,fun e he => resampling_product_tightens _ _ _ _ he htight⟩
  filter_upwards [hf,Filter.eventually_all.mpr hanc,Filter.eventually_all.mpr hm] with p hpos hsel hmut
  have hga := (HMC.gather_options_some (fun j => boxFiniteSelect p ((b p).weights (a p).1) ((b p).uniforms j)) anc).mpr hsel
  have hgo := (HMC.gather_options_some (fun j => (b p).mutate (a p).1 j (anc j)) (pop p)).mpr hmut
  simp [continuousBoxUpdate,continuousStageBox,hfactor p,hpos,hga,hgo]

/-- A finite certificate trace records only local eventual update
identities. The run proof below constructs a common precision budget,
not a different exact tape for each stage. The previous theorem builds
positive-step identities from primitive numerical hypotheses. -/
inductive RunResolutionTrace : List (Nat → ContinuousBoxInput B n) →
    (Nat → ContinuousBoxState B n) → (Nat → Option (ContinuousBoxState B n)) → Prop
  | done (a : Nat → ContinuousBoxState B n) : RunResolutionTrace [] a (fun p => some (a p))
  | extinct (b : Nat → ContinuousBoxInput B n) (bs : List (Nat → ContinuousBoxInput B n)) (a : Nat → ContinuousBoxState B n)
      (h : ∀ᶠ p in atTop, continuousBoxUpdate p (b p) (a p) = some none) : RunResolutionTrace (b::bs) a (fun _ => none)
  | step (b : Nat → ContinuousBoxInput B n) (bs : List (Nat → ContinuousBoxInput B n)) (a next : Nat → ContinuousBoxState B n)
      (out : Nat → Option (ContinuousBoxState B n))
      (h : ∀ᶠ p in atTop, continuousBoxUpdate p (b p) (a p) = some (some (next p)))
      (tail : RunResolutionTrace bs next out) : RunResolutionTrace (b::bs) a out

theorem continuous_run_eventually (bs : List (Nat → ContinuousBoxInput B n))
    (a : Nat → ContinuousBoxState B n) (out : Nat → Option (ContinuousBoxState B n))
    (h : RunResolutionTrace bs a out) :
    ∀ᶠ p in atTop, continuousBoxRun p (bs.map (fun b => b p)) (a p) = some (out p) := by
  induction h with
  | done a => exact Filter.Eventually.of_forall (fun _ => rfl)
  | extinct b bs a h =>
    filter_upwards [h] with p hp
    simp [continuousBoxRun,hp]
  | step b bs a next out h tail ih =>
    filter_upwards [h,ih] with p hp ht
    simpa [continuousBoxRun,hp] using ht

/-- Retry the complete numerical run at explicitly listed precisions.
The stage inputs and initial boxes are indexed by precision only; soundness
requires them to represent one fixed source tape. `some (p,none)` is
certified extinction. Outer `none` is genuine budget exhaustion. -/
def continuousPrecisionRun (bs : List (Nat → ContinuousBoxInput B n))
    (a : Nat → ContinuousBoxState B n) (ps : List Nat) : Option (Nat × Option (ContinuousBoxState B n)) :=
  ps.findSome? (fun p => (continuousBoxRun p (bs.map (fun b => b p)) (a p)).map (fun v => (p,v)))

theorem continuous_precision_run_found (bs : List (Nat → ContinuousBoxInput B n))
    (a : Nat → ContinuousBoxState B n) (ps : List Nat) (p : Nat) (out : Option (ContinuousBoxState B n))
    (h : continuousPrecisionRun bs a ps = some (p,out)) :
    p ∈ ps ∧ continuousBoxRun p (bs.map (fun b => b p)) (a p) = some out := by
  induction ps with
  | nil => simp [continuousPrecisionRun] at h
  | cons k ks ih =>
    cases he : continuousBoxRun k (bs.map (fun b => b k)) (a k) with
    | none =>
      obtain ⟨hm,hv⟩ := ih (by simpa [continuousPrecisionRun,List.findSome?,he] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩
    | some v =>
      have hh : k = p ∧ v = out := by simpa [continuousPrecisionRun,List.findSome?,he] using h
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨List.mem_cons_self,he⟩

theorem continuous_precision_run_none (bs : List (Nat → ContinuousBoxInput B n))
    (a : Nat → ContinuousBoxState B n) (ps : List Nat) : continuousPrecisionRun bs a ps = none ↔
    ∀ p ∈ ps, continuousBoxRun p (bs.map (fun b => b p)) (a p) = none := by
  induction ps with
  | nil => simp [continuousPrecisionRun]
  | cons k ks ih => cases he : continuousBoxRun k (bs.map (fun b => b k)) (a k) <;> simp [continuousPrecisionRun,List.findSome?,he,ih] at *

theorem continuous_precision_run_finite (bs : List (Nat → ContinuousBoxInput B n))
    (a : Nat → ContinuousBoxState B n) (out : Nat → Option (ContinuousBoxState B n)) (h : RunResolutionTrace bs a out) :
    ∃ k p v, continuousPrecisionRun bs a (List.range (k+1)) = some (p,v) := by
  obtain ⟨k,hk⟩ := (continuous_run_eventually bs a out h).exists
  cases hs : continuousPrecisionRun bs a (List.range (k+1)) with
  | none =>
    have he := (continuous_precision_run_none bs a _).mp hs k (List.mem_range.mpr (Nat.lt_succ_self _))
    simp [he] at hk
  | some pv => exact ⟨k,pv.1,pv.2,hs⟩

theorem continuous_precision_run_sound (R : B → X → Prop) (bs : List (Nat → ContinuousBoxInput B n))
    (a : Nat → ContinuousBoxState B n) (rs : List (ContinuousExactInput X n)) (x : ContinuousExactState X n)
    (ps : List Nat) (p : Nat) (out : Option (ContinuousBoxState B n))
    (h : ∀ p ∈ ps, List.Forall₂ (ContinuousInputRefines R) (bs.map (fun b => b p)) rs ∧ ContinuousStateRefines R (a p) x)
    (ho : continuousPrecisionRun bs a ps = some (p,out)) :
    ∃ ref, continuousExactRun rs x = some ref ∧ ContinuousResultRefines R out ref := by
  obtain ⟨hm,he⟩ := continuous_precision_run_found bs a ps p out ho
  exact continuous_box_run_sound p R _ rs (h p hm).1 _ x (h p hm).2 out he

end AxiomInfer.SMC

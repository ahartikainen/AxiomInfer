import AxiomInferConvergenceProvider.Log
import AxiomInfer.Probability.GaussianRejection

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Probability Filter
open scoped Topology

/-- Endpoint convergence composes through the actual rational interval operations. -/
theorem gaussian_tightening_point (x : ℚ) :
    TighteningScalar (fun _ => RatInterval.point x) (x : ℝ) := by
  exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩

theorem gaussian_tightening_neg (a : Nat → RatInterval) (x : ℝ) (ha : TighteningScalar a x) :
    TighteningScalar (fun n => (a n).neg) (-x) := by
  exact ⟨by simpa [RatInterval.neg] using ha.2.neg,by simpa [RatInterval.neg] using ha.1.neg⟩

theorem gaussian_tightening_sub (a b : Nat → RatInterval) (x y : ℝ)
    (ha : TighteningScalar a x) (hb : TighteningScalar b y) :
    TighteningScalar (fun n => (a n).sub (b n)) (x-y) := by
  exact ⟨by simpa [RatInterval.sub,RatInterval.add,RatInterval.neg,sub_eq_add_neg] using ha.1.sub hb.2,
    by simpa [RatInterval.sub,RatInterval.add,RatInterval.neg,sub_eq_add_neg] using ha.2.sub hb.1⟩

theorem gaussian_tightening_mul (a b : Nat → RatInterval) (x y : ℝ)
    (ha : TighteningScalar a x) (hb : TighteningScalar b y) :
    TighteningScalar (fun n => (a n).mul (b n)) (x*y) := by
  have ll := ha.1.mul hb.1
  have lh := ha.1.mul hb.2
  have hl := ha.2.mul hb.1
  have hh := ha.2.mul hb.2
  exact ⟨by simpa [RatInterval.mul] using (ll.min lh).min (hl.min hh),
    by simpa [RatInterval.mul] using (ll.max lh).max (hl.max hh)⟩

/-- Use the very same log-domain accept/reject threshold as gaussianTrialBox,
but compute both logarithms using the proved convergent series. -/
def gaussianSeriesThreshold (lu : RatInterval) : RatInterval :=
  let s := lu.neg.sub (RatInterval.point 1)
  (s.mul s).mul (RatInterval.point (-1/2))

def gaussianSeriesDecision (negative : Bool) (lu lv : RatInterval) : Option (Option RatInterval) :=
  let h := gaussianSeriesThreshold lu
  if lv.hi ≤ h.lo then some (some (if negative then lu else lu.neg))
  else if h.hi < lv.lo then some none else none

def gaussianSeriesTrialBox (terms : Nat) (negative : Bool) (u v : RatInterval) : Option (Option RatInterval) := do
  let lu ← logSeriesInterval u terms
  let lv ← logSeriesInterval v terms
  gaussianSeriesDecision negative lu lv

theorem gaussian_series_threshold_sound (lu : RatInterval) (u : ℝ)
    (hu : Contains lu.real (Real.log u)) :
    Contains (gaussianSeriesThreshold lu).real (-((exponentialDraw u-1)^2/2)) := by
  have hr : Contains lu.neg.real (exponentialDraw u) := rat_neg_sound _ _ hu
  let s := lu.neg.sub (RatInterval.point 1)
  have hs : Contains s.real (exponentialDraw u-1) := rat_sub_sound _ _ _ _ hr (rat_point_sound 1)
  have hh := rat_mul_sound (s.mul s) (RatInterval.point (-1/2)) _ _ (rat_mul_sound _ _ _ _ hs hs) (rat_point_sound (-1/2))
  unfold gaussianSeriesThreshold
  convert hh using 1
  push_cast
  ring

theorem gaussian_series_decision_sound (negative : Bool) (lu lv : RatInterval) (u v : ℝ)
    (hu : Contains lu.real (Real.log u)) (hv : Contains lv.real (Real.log v))
    (result : Option RatInterval) (h : gaussianSeriesDecision negative lu lv = some result) :
    Option.Rel (fun box x => Contains box.real x) result (gaussianTrial negative u v) := by
  have hh := gaussian_series_threshold_sound lu u hu
  change (if lv.hi ≤ (gaussianSeriesThreshold lu).lo then some (some (if negative then lu else lu.neg))
    else if (gaussianSeriesThreshold lu).hi < lv.lo then some none else none) = some result at h
  by_cases hle : lv.hi ≤ (gaussianSeriesThreshold lu).lo
  · rw [ite_eq_left hle] at h
    have he : (lv.hi : ℝ) ≤ (gaussianSeriesThreshold lu).lo := by exact_mod_cast hle
    have ht := hv.2.trans (he.trans hh.1)
    rw [← Option.some.inj h,gaussianTrial,ite_eq_left ht]
    apply Option.Rel.some
    cases negative
    · exact rat_neg_sound _ _ hu
    · change Contains lu.real (-exponentialDraw u)
      simpa [exponentialDraw] using hu
  · rw [ite_eq_right hle] at h
    by_cases hlt : (gaussianSeriesThreshold lu).hi < lv.lo
    · rw [ite_eq_left hlt] at h
      have he : ((gaussianSeriesThreshold lu).hi : ℝ) < lv.lo := by exact_mod_cast hlt
      have ht := hh.2.trans_lt (he.trans_le hv.1)
      rw [← Option.some.inj h,gaussianTrial,ite_eq_right (not_le_of_gt ht)]
      exact Option.Rel.none
    · rw [ite_eq_right hlt] at h
      contradiction

theorem gaussian_series_trial_sound (terms : Nat) (negative : Bool) (u v : RatInterval)
    (ur vr : ℝ) (hu : Contains u.real ur) (hv : Contains v.real vr) (result : Option RatInterval)
    (h : gaussianSeriesTrialBox terms negative u v = some result) :
    Option.Rel (fun box x => Contains box.real x) result (gaussianTrial negative ur vr) := by
  unfold gaussianSeriesTrialBox at h
  cases hlu : logSeriesInterval u terms with
  | none => simp [hlu] at h
  | some lu =>
    cases hlv : logSeriesInterval v terms with
    | none => simp [hlu,hlv] at h
    | some lv =>
      simp [hlu,hlv] at h
      exact gaussian_series_decision_sound _ _ _ _ _
        (log_series_interval_sound _ _ _ _ hu hlu) (log_series_interval_sound _ _ _ _ hv hlv) result h

theorem gaussian_series_threshold_tightening (lu : Nat → RatInterval) (u : ℝ)
    (hu : TighteningScalar lu (Real.log u)) :
    TighteningScalar (fun n => gaussianSeriesThreshold (lu n)) (-((exponentialDraw u-1)^2/2)) := by
  have hs := gaussian_tightening_sub (fun n => (lu n).neg) (fun _ => RatInterval.point 1)
    (-Real.log u) (1 : ℝ) (gaussian_tightening_neg _ _ hu) (by exact_mod_cast gaussian_tightening_point 1)
  have hm := gaussian_tightening_mul _ _ _ _ hs hs
  have hc := gaussian_tightening_mul _ (fun _ => RatInterval.point (-1/2)) _ ((-1/2 : ℚ) : ℝ) hm
    (gaussian_tightening_point (-1/2))
  convert hc using 1 <;> simp [gaussianSeriesThreshold,exponentialDraw]
  ring

/-- A resolved scalar tape either proves exhaustion, or returns an
interval sequence converging to the same exact accepted variate. -/
def GaussianSeriesProgress (a : Nat → Option (Option RatInterval)) (r : Option ℝ) : Prop :=
  match r with
  | none => ∀ᶠ n in atTop, a n = some none
  | some x => ∃ out : Nat → RatInterval,
      (∀ᶠ n in atTop, a n = some (some (out n))) ∧ TighteningScalar out x

/-- Both strict decisions eventually resolve, and accepted values tighten.
The equality boundary is intentionally excluded; no tie is decided by
an artificial numerical rejection. -/
theorem gaussian_series_trial_progress (negative : Bool) (u v : Nat → RatInterval) (ur vr : ℝ)
    (hup : 0 < ur) (hvp : 0 < vr) (hu : TighteningScalar u ur) (hv : TighteningScalar v vr)
    (hne : Real.log vr ≠ -((exponentialDraw ur-1)^2/2)) :
    GaussianSeriesProgress (fun n => gaussianSeriesTrialBox n negative (u n) (v n)) (gaussianTrial negative ur vr) := by
  obtain ⟨lu, hlu, hlt⟩ := log_series_interval_tightening u ur hup hu
  obtain ⟨lv, hlv, hvt⟩ := log_series_interval_tightening v vr hvp hv
  have ht := gaussian_series_threshold_tightening lu ur hlt
  rcases lt_or_gt_of_ne hne with hlt' | hgt
  · rw [gaussianTrial,ite_eq_left hlt'.le]
    change ∃ out : Nat → RatInterval,
      (∀ᶠ n in atTop, gaussianSeriesTrialBox n negative (u n) (v n) = some (some (out n))) ∧
      TighteningScalar out (laplaceDraw negative ur)
    refine ⟨fun n => if negative then lu n else (lu n).neg,?_,?_⟩
    · filter_upwards [hlu,hlv,hvt.2.eventually_lt ht.1 hlt'] with n h1 h2 h3
      have he : (lv n).hi ≤ (gaussianSeriesThreshold (lu n)).lo := by exact_mod_cast h3.le
      simp [gaussianSeriesTrialBox,h1,h2,gaussianSeriesDecision,he]
    · cases negative
      · exact gaussian_tightening_neg _ _ hlt
      · simpa [laplaceDraw,exponentialDraw] using hlt
  · rw [gaussianTrial,ite_eq_right (not_le_of_gt hgt)]
    change ∀ᶠ n in atTop, gaussianSeriesTrialBox n negative (u n) (v n) = some none
    filter_upwards [hlu,hlv,ht.2.eventually_lt hvt.1 hgt] with n h1 h2 h3
    have he : (gaussianSeriesThreshold (lu n)).hi < (lv n).lo := by exact_mod_cast h3
    have hn : ¬ (lv n).hi ≤ (gaussianSeriesThreshold (lu n)).lo :=
      not_le_of_gt ((gaussianSeriesThreshold (lu n)).ordered.trans_lt (he.trans_le (lv n).ordered))
    simp [gaussianSeriesTrialBox,h1,h2,gaussianSeriesDecision,hn,he]

end AxiomInfer.Provider

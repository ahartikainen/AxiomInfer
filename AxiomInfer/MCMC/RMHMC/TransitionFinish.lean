import AxiomInfer.MCMC.HMC.IntervalTrajectory
import AxiomInfer.MCMC.RMHMC.AcceptanceResolution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Separate acceptance arithmetic from trajectory certification; the
original log uniform is never replaced on failure. -/
def ratGuardedFinish {d : Nat} (E : Phase (BoxVec d) → RatInterval)
    (a : Phase (BoxVec d)) (u : RatInterval) (probe : Option (Option (Phase (BoxVec d)))) : Option (Phase (BoxVec d)) :=
  match probe with
  | none => none
  | some none => some a
  | some (some candidate) => match ratLogDecision u (E a) (E candidate) with
    | .accept => some candidate
    | .reject => some a
    | .ambiguous => none

/-- The arithmetic result represents the exact selected phase for an
admitted proposal. This theorem only needs the certified endpoint and
energy enclosures, not the internal implicit solver. -/
theorem rat_guarded_finish_admitted_sound {d : Nat} (E : Phase (BoxVec d) → RatInterval)
    (H : Phase (RealVec d) → ℝ) (a candidate out : Phase (BoxVec d))
    (z y : Phase (RealVec d)) (u : RatInterval) (r : ℝ)
    (ha : phaseContains a z) (hb : phaseContains candidate y)
    (hu : Contains u.real r) (hA : Contains (E a).real (H z))
    (hB : Contains (E candidate).real (H y))
    (ho : ratGuardedFinish E a u (some (some candidate)) = some out) :
    phaseContains out (if r ≤ min 0 (H z-H y) then y else z) := by
  cases hd : ratLogDecision u (E a) (E candidate) with
  | accept =>
    have hp := rat_log_accept_sound _ _ _ _ _ _ hu hA hB hd
    have he : candidate = out := by simpa [ratGuardedFinish,hd] using ho
    rw [← he,if_pos hp]
    exact hb
  | reject =>
    have hp := rat_log_reject_sound _ _ _ _ _ _ hu hA hB hd
    have he : a = out := by simpa [ratGuardedFinish,hd] using ho
    rw [← he,if_neg (not_le_of_gt hp)]
    exact ha
  | ambiguous => simp [ratGuardedFinish,hd] at ho

/-- Once a genuine exclusion is certified, no acceptance comparison is
needed. This includes exact holding transitions at zero energy change. -/
theorem rat_guarded_excluded_eventually {d : Nat} (E : Nat → Phase (BoxVec d) → RatInterval)
    (a : Nat → Phase (BoxVec d)) (u : Nat → RatInterval) (probe : Nat → Option (Option (Phase (BoxVec d))))
    (h : ∀ᶠ p in atTop, probe p = some none) :
    ∀ᶠ p in atTop, ratGuardedFinish (E p) (a p) (u p) (probe p) = some (a p) := by
  filter_upwards [h] with p hp
  simp [ratGuardedFinish,hp]

/-- Admission, tightening energies and a strict MH inequality suffice
for eventual completion of the actual final-stage arithmetic. -/
theorem rat_guarded_admitted_eventually {d : Nat} (E : Nat → Phase (BoxVec d) → RatInterval)
    (a candidate : Nat → Phase (BoxVec d)) (u : Nat → RatInterval)
    (probe : Nat → Option (Option (Phase (BoxVec d)))) (x y z : ℝ)
    (hprobe : ∀ᶠ p in atTop, probe p = some (some (candidate p)))
    (hu : TighteningScalar u x) (ha : TighteningScalar (fun p => E p (a p)) y)
    (hb : TighteningScalar (fun p => E p (candidate p)) z) (hne : x ≠ min 0 (y-z)) :
    ∀ᶠ p in atTop, (ratGuardedFinish (E p) (a p) (u p) (probe p)).isSome = true := by
  filter_upwards [hprobe,rat_log_decision_eventually _ _ _ _ _ _ hu ha hb hne] with p hp hd
  cases h : ratLogDecision (u p) (E p (a p)) (E p (candidate p)) <;> simp [ratGuardedFinish,hp,h] at hd ⊢

/-- The same phase point is used at every precision, with an explicit
finite budget. Exhaustion stays unresolved. -/
def guardedPrecisionSearch {d : Nat} (eval : Nat → Option (Phase (BoxVec d))) (ps : List Nat) : Option (Nat × Phase (BoxVec d)) :=
  ps.findSome? (fun p => (eval p).map (fun out => (p,out)))

theorem guarded_precision_search_sound {d : Nat} (eval : Nat → Option (Phase (BoxVec d))) (ps : List Nat)
    (p : Nat) (out : Phase (BoxVec d)) (h : guardedPrecisionSearch eval ps = some (p,out)) :
    p ∈ ps ∧ eval p = some out := by
  induction ps with
  | nil => simp [guardedPrecisionSearch] at h
  | cons k ks ih =>
    cases he : eval k with
    | none =>
      obtain ⟨hm,hv⟩ := ih (by simpa [guardedPrecisionSearch,List.findSome?,he] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩
    | some v =>
      have hh : k = p ∧ v = out := by simpa [guardedPrecisionSearch,List.findSome?,he] using h
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨List.mem_cons_self,he⟩

theorem guarded_precision_search_none {d : Nat} (eval : Nat → Option (Phase (BoxVec d))) (ps : List Nat) :
    guardedPrecisionSearch eval ps = none ↔ ∀ p ∈ ps, eval p = none := by
  induction ps with
  | nil => simp [guardedPrecisionSearch]
  | cons k ks ih => cases he : eval k <;> simp [guardedPrecisionSearch,List.findSome?,he,ih] at *

theorem guarded_precision_search_finite {d : Nat} (eval : Nat → Option (Phase (BoxVec d)))
    (h : ∀ᶠ p in atTop, (eval p).isSome = true) :
    ∃ k p out, guardedPrecisionSearch eval (List.range (k+1)) = some (p,out) := by
  obtain ⟨k,hk⟩ := h.exists
  cases hs : guardedPrecisionSearch eval (List.range (k+1)) with
  | none =>
    have hn := (guarded_precision_search_none _ _).mp hs k (List.mem_range.mpr (Nat.lt_succ_self _))
    simp [hn] at hk
  | some po => exact ⟨k,po.1,po.2,hs⟩

/-- Conditional almost-sure completion for a fixed exact trajectory.
The guard certificates and energies must eventually stabilize; this
is not an assertion that arbitrary models supply those certificates. -/
theorem rat_guarded_precision_ae {d : Nat} (E : Nat → Phase (BoxVec d) → RatInterval)
    (a candidate : Nat → Phase (BoxVec d)) (u : ℝ → Nat → RatInterval)
    (probe : Nat → Option (Option (Phase (BoxVec d)))) (y z : ℝ)
    (hprobe : (∀ᶠ p in atTop, probe p = some none) ∨ (∀ᶠ p in atTop, probe p = some (some (candidate p))))
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r))
    (ha : TighteningScalar (fun p => E p (a p)) y) (hb : TighteningScalar (fun p => E p (candidate p)) z) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∃ k p out,
      guardedPrecisionSearch (fun p => ratGuardedFinish (E p) (a p) (u r p) (probe p)) (List.range (k+1)) = some (p,out) := by
  filter_upwards [hu,log_uniform_no_tie (min 0 (y-z))] with r hr hne
  apply guarded_precision_search_finite
  rcases hprobe with h | h
  · filter_upwards [rat_guarded_excluded_eventually E a (u r) probe h] with p hp
    simp [hp]
  · exact rat_guarded_admitted_eventually E a candidate (u r) probe _ _ _ h hr ha hb hne

end AxiomInfer.RMHMC

import AxiomInfer.Numerics.RationalInterval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Exact rational acceptance test, avoiding an extra dyadic conversion.
It is still a three-way decision: overlap is unresolved. -/
def ratLogDecision (u a b : RatInterval) : Decision :=
  if u.hi ≤ min 0 (a.lo-b.hi) then .accept
  else if min 0 (a.hi-b.lo) < u.lo then .reject else .ambiguous

theorem rat_log_accept_sound (u a b : RatInterval) (x y z : ℝ)
    (hu : Contains u.real x) (ha : Contains a.real y) (hb : Contains b.real z)
    (h : ratLogDecision u a b = .accept) : x ≤ min 0 (y-z) := by
  have he : u.hi ≤ min 0 (a.lo-b.hi) := by
    unfold ratLogDecision at h
    split at h
    · assumption
    · split at h <;> contradiction
  have h' : (u.hi : ℝ) ≤ min 0 ((a.lo : ℝ)-(b.hi : ℝ)) := by exact_mod_cast he
  exact hu.2.trans (h'.trans (min_le_min le_rfl (sub_le_sub ha.1 hb.2)))

theorem rat_log_reject_sound (u a b : RatInterval) (x y z : ℝ)
    (hu : Contains u.real x) (ha : Contains a.real y) (hb : Contains b.real z)
    (h : ratLogDecision u a b = .reject) : min 0 (y-z) < x := by
  have he : min 0 (a.hi-b.lo) < u.lo := by
    unfold ratLogDecision at h
    split at h
    · contradiction
    · split at h
      · assumption
      · contradiction
  have h' : min 0 ((a.hi : ℝ)-(b.lo : ℝ)) < (u.lo : ℝ) := by exact_mod_cast he
  exact (min_le_min le_rfl (sub_le_sub ha.2 hb.1)).trans_lt (h'.trans_le hu.1)

def TighteningScalar (a : Nat → RatInterval) (x : ℝ) : Prop :=
  Tendsto (fun n => ((a n).lo : ℝ)) atTop (𝓝 x) ∧ Tendsto (fun n => ((a n).hi : ℝ)) atTop (𝓝 x)

/-- Both strict decisions eventually resolve as certified endpoints
converge. Equality is deliberately not included in the theorem. -/
theorem rat_log_decision_eventually (u a b : Nat → RatInterval) (x y z : ℝ)
    (hu : TighteningScalar u x) (ha : TighteningScalar a y) (hb : TighteningScalar b z)
    (hne : x ≠ min 0 (y-z)) :
    ∀ᶠ n in atTop, ratLogDecision (u n) (a n) (b n) ≠ .ambiguous := by
  have hlo : Tendsto (fun n => min 0 ((a n).lo-(b n).hi : ℝ)) atTop (𝓝 (min 0 (y-z))) :=
    tendsto_const_nhds.min (ha.1.sub hb.2)
  have hhi : Tendsto (fun n => min 0 ((a n).hi-(b n).lo : ℝ)) atTop (𝓝 (min 0 (y-z))) :=
    tendsto_const_nhds.min (ha.2.sub hb.1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [hu.2.eventually_lt hlo hlt] with n hn
    have hh : (u n).hi ≤ min 0 ((a n).lo-(b n).hi) := by exact_mod_cast hn.le
    simp [ratLogDecision,hh]
  · filter_upwards [hhi.eventually_lt hu.1 hgt] with n hn
    have hh : min 0 ((a n).hi-(b n).lo) < (u n).lo := by exact_mod_cast hn
    unfold ratLogDecision
    split <;> simp [hh]

/-- The acceptance equality has zero probability for the actual
continuous uniform source, even at threshold zero. -/
theorem log_uniform_no_tie (c : ℝ) : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 1)), Real.log u ≠ c := by
  have hpos : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 1)), u ∈ Ioc 0 1 := ae_restrict_mem measurableSet_Ioc
  have hnull : ((volume : Measure ℝ).restrict (Ioc 0 1)) {Real.exp c} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  have hn : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 1)), u ∉ ({Real.exp c} : Set ℝ) := by
    exact ae_iff.mpr (by simpa using hnull)
  filter_upwards [hpos,hn] with u hp hne he
  apply hne
  have he' := congrArg Real.exp he
  simpa [Real.exp_log hp.1] using he'

/-- Finite precision attempts use the same original draw and exact
energies. An ambiguous attempt is not a rejection. -/
def ratLogSearch (u a b : Nat → RatInterval) : List Nat → Option (Nat × Bool)
  | [] => none
  | p::ps => match ratLogDecision (u p) (a p) (b p) with
    | .accept => some (p,true)
    | .reject => some (p,false)
    | .ambiguous => ratLogSearch u a b ps

theorem rat_log_search_decided (u a b : Nat → RatInterval) (ps : List Nat) (p : Nat) (r : Bool)
    (h : ratLogSearch u a b ps = some (p,r)) :
    p ∈ ps ∧ ratLogDecision (u p) (a p) (b p) = (if r then .accept else .reject) := by
  induction ps with
  | nil => simp [ratLogSearch] at h
  | cons k ks ih =>
    cases hd : ratLogDecision (u k) (a k) (b k) with
    | accept =>
      have he : k = p ∧ true = r := by simpa [ratLogSearch,hd] using h
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨List.mem_cons_self,by simpa using hd⟩
    | reject =>
      have he : k = p ∧ false = r := by simpa [ratLogSearch,hd] using h
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨List.mem_cons_self,by simpa using hd⟩
    | ambiguous =>
      obtain ⟨hm,hv⟩ := ih (by simpa [ratLogSearch,hd] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩

theorem rat_log_search_sound (u a b : Nat → RatInterval) (ps : List Nat) (p : Nat) (r : Bool)
    (x y z : ℝ) (hu : ∀ p, Contains (u p).real x) (ha : ∀ p, Contains (a p).real y)
    (hb : ∀ p, Contains (b p).real z) (h : ratLogSearch u a b ps = some (p,r)) :
    r = true ↔ x ≤ min 0 (y-z) := by
  have hd := (rat_log_search_decided u a b ps p r h).2
  cases r with
  | false =>
    have hr := rat_log_reject_sound _ _ _ _ _ _ (hu p) (ha p) (hb p) (by simpa using hd)
    simp [not_le_of_gt hr]
  | true =>
    have hr := rat_log_accept_sound _ _ _ _ _ _ (hu p) (ha p) (hb p) (by simpa using hd)
    simp [hr]

theorem rat_log_search_none (u a b : Nat → RatInterval) (ps : List Nat) :
    ratLogSearch u a b ps = none ↔ ∀ p ∈ ps, ratLogDecision (u p) (a p) (b p) = .ambiguous := by
  induction ps with
  | nil => simp [ratLogSearch]
  | cons p ps ih => cases hd : ratLogDecision (u p) (a p) (b p) <;> simp [ratLogSearch,hd,ih]

theorem rat_log_search_finite (u a b : Nat → RatInterval) (x y z : ℝ)
    (hu : TighteningScalar u x) (ha : TighteningScalar a y) (hb : TighteningScalar b z)
    (hne : x ≠ min 0 (y-z)) :
    ∃ k p r, ratLogSearch u a b (List.range (k+1)) = some (p,r) := by
  obtain ⟨k,hk⟩ := (rat_log_decision_eventually u a b x y z hu ha hb hne).exists
  cases hs : ratLogSearch u a b (List.range (k+1)) with
  | none => exact (hk ((rat_log_search_none _ _ _ _).mp hs k (List.mem_range.mpr (Nat.lt_succ_self _)))).elim
  | some out => exact ⟨k,out.1,out.2,hs⟩

/-- At fixed exact old/new energies, conditional on tightening endpoints,
a finite precision prefix resolves almost surely under the actual
continuous acceptance source. No bounded uniform precision is asserted. -/
theorem rat_log_search_ae (u : ℝ → Nat → RatInterval) (a b : Nat → RatInterval) (y z : ℝ)
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r))
    (ha : TighteningScalar a y) (hb : TighteningScalar b z) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      ∃ k p accepted, ratLogSearch (u r) a b (List.range (k+1)) = some (p,accepted) := by
  filter_upwards [hu, log_uniform_no_tie (min 0 (y-z))] with r hr hne
  exact rat_log_search_finite _ _ _ _ _ _ hr ha hb hne

end AxiomInfer.RMHMC

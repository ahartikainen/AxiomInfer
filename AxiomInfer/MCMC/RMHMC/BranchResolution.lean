import AxiomInfer.MCMC.RMHMC.BranchConstruction
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

/-- Convergence of both endpoints is a stronger condition than soundness
alone. An oracle that always returns a huge box is sound but not resolving. -/
def TighteningBox {d : Nat} (a : Nat → BoxVec d) (x : Vec d) : Prop :=
  ∀ i, Tendsto (fun n => ((a n i).lo : ℝ)) atTop (𝓝 (x i)) ∧
       Tendsto (fun n => ((a n i).hi : ℝ)) atTop (𝓝 (x i))

theorem box_subset_eventually {d : Nat} (domain : BoxVec d) (a : Nat → BoxVec d) (x : Vec d)
    (h : TighteningBox a x) (hi : ∀ i, ((domain i).lo : ℝ) < x i ∧ x i < (domain i).hi) :
    ∀ᶠ n in atTop, boxSubset (a n) domain = true := by
  have he (i : Fin d) : ∀ᶠ n in atTop,
      ((domain i).lo : ℝ) < (a n i).lo ∧ ((a n i).hi : ℝ) < (domain i).hi := by
    filter_upwards [tendsto_const_nhds.eventually_lt (h i).1 (hi i).1,
      (h i).2.eventually_lt tendsto_const_nhds (hi i).2] with n hl hu using And.intro hl hu
  filter_upwards [Filter.eventually_all.mpr he] with n hn
  apply decide_eq_true
  exact fun i => ⟨by exact_mod_cast (hn i).1.le, by exact_mod_cast (hn i).2.le⟩

theorem box_separated_eventually {d : Nat} (a b : Nat → BoxVec d) (x y : Vec d)
    (ha : TighteningBox a x) (hb : TighteningBox b y) (hne : x ≠ y) :
    ∀ᶠ n in atTop, boxesSeparated (a n) (b n) = true := by
  have hex : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hex
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · filter_upwards [(ha i).2.eventually_lt (hb i).1 hlt] with n hn
    exact decide_eq_true ⟨i,Or.inl (by exact_mod_cast hn)⟩
  · filter_upwards [(hb i).2.eventually_lt (ha i).1 hgt] with n hn
    exact decide_eq_true ⟨i,Or.inr (by exact_mod_cast hn)⟩

theorem box_outside_eventually {d : Nat} (domain : BoxVec d) (a : Nat → BoxVec d) (x : Vec d)
    (h : TighteningBox a x) (hx : x ∉ rootDomain domain) :
    ∀ᶠ n in atTop, boxesSeparated (a n) domain = true := by
  have he : ∃ i, x i < ((domain i).lo : ℝ) ∨ ((domain i).hi : ℝ) < x i := by
    by_contra! hn
    exact hx ((root_domain_mem _ _).mpr (fun i => ⟨(hn i).1,(hn i).2⟩))
  obtain ⟨i,hi⟩ := he
  rcases hi with hlo | hhi
  · filter_upwards [(h i).2.eventually_lt tendsto_const_nhds hlo] with n hn
    exact decide_eq_true ⟨i,Or.inl (by exact_mod_cast hn)⟩
  · filter_upwards [tendsto_const_nhds.eventually_lt (h i).1 hhi] with n hn
    exact decide_eq_true ⟨i,Or.inr (by exact_mod_cast hn)⟩

theorem classify_phase_inside_eventually {d : Nat} (domain : Phase (BoxVec d))
    (a : Nat → Phase (BoxVec d)) (z : Phase (Vec d))
    (hq : TighteningBox (fun n => (a n).1) z.1) (hp : TighteningBox (fun n => (a n).2) z.2)
    (hi : ∀ i, ((domain.1 i).lo : ℝ) < z.1 i ∧ z.1 i < (domain.1 i).hi)
    (hj : ∀ i, ((domain.2 i).lo : ℝ) < z.2 i ∧ z.2 i < (domain.2 i).hi) :
    ∀ᶠ n in atTop, classifyPhaseDomain domain (a n) = some true := by
  filter_upwards [box_subset_eventually domain.1 _ _ hq hi,box_subset_eventually domain.2 _ _ hp hj] with n h1 h2
  simp [classifyPhaseDomain,h1,h2]

theorem classify_phase_outside_eventually {d : Nat} (domain : Phase (BoxVec d))
    (a : Nat → Phase (BoxVec d)) (z : Phase (Vec d))
    (hq : TighteningBox (fun n => (a n).1) z.1) (hp : TighteningBox (fun n => (a n).2) z.2)
    (hs : ∀ n, phaseContains (a n) z) (hz : z ∉ phaseDomain domain) :
    ∀ᶠ n in atTop, classifyPhaseDomain domain (a n) = some false := by
  have hno (n : Nat) : (boxSubset (a n).1 domain.1 && boxSubset (a n).2 domain.2) ≠ true := by
    intro h
    exact hz ⟨box_subset_sound _ _ _ (Bool.and_eq_true_iff.mp h).1 (hs n).1,
      box_subset_sound _ _ _ (Bool.and_eq_true_iff.mp h).2 (hs n).2⟩
  by_cases h : z.1 ∈ rootDomain domain.1
  · have hn : z.2 ∉ rootDomain domain.2 := fun hh => hz ⟨h,hh⟩
    filter_upwards [box_outside_eventually domain.2 _ _ hp hn] with n he
    simp [classifyPhaseDomain,hno n,phaseSeparated,he]
  · filter_upwards [box_outside_eventually domain.1 _ _ hq h] with n he
    simp [classifyPhaseDomain,hno n,phaseSeparated,he]

/-- Reversal-domain inclusion is eventually certified for a root strictly
inside both fixed regions. Boundary roots deliberately remain excluded
from this progress theorem. -/
theorem reverse_domain_inclusion_eventually {d : Nat} (kick drift : BoxVec d)
    (r q : Nat → BoxVec d) (root pos : Vec d)
    (hr : TighteningBox r root) (hq : TighteningBox q pos)
    (hk : ∀ i, ((kick i).lo : ℝ) < -root i ∧ -root i < (kick i).hi)
    (hd : ∀ i, ((drift i).lo : ℝ) < pos i ∧ pos i < (drift i).hi) :
    ∀ᶠ n in atTop, boxSubset (fun i => (r n i).neg) kick = true ∧ boxSubset (q n) drift = true := by
  have hn : TighteningBox (fun n i => (r n i).neg) (-root) := by
    intro i
    exact ⟨by simpa only [RatInterval.neg,Rat.cast_neg,Pi.neg_apply] using (hr i).2.neg,
      by simpa only [RatInterval.neg,Rat.cast_neg,Pi.neg_apply] using (hr i).1.neg⟩
  exact (box_subset_eventually kick _ _ hn hk).and (box_subset_eventually drift q pos hq hd)

/-- Bounded increasing-precision search. The caller supplies evaluations
of the same mathematical transition, not independent random trials. -/
def firstResolved {α : Type} (eval : Nat → Option α) : List Nat → Option (Nat × α)
  | [] => none
  | n::ns => match eval n with
    | none => firstResolved eval ns
    | some a => some (n,a)

theorem first_resolved_sound {α : Type} (eval : Nat → Option α) (ps : List Nat) (n : Nat) (a : α)
    (h : firstResolved eval ps = some (n,a)) : n ∈ ps ∧ eval n = some a := by
  induction ps with
  | nil => simp [firstResolved] at h
  | cons p rest ih =>
    cases he : eval p with
    | none =>
      obtain ⟨hm,hv⟩ := ih (by simpa [firstResolved,he] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩
    | some v =>
      have hh : p = n ∧ v = a := by simpa [firstResolved,he] using h
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨List.mem_cons_self,he⟩

theorem first_resolved_none_iff {α : Type} (eval : Nat → Option α) (ps : List Nat) :
    firstResolved eval ps = none ↔ ∀ n ∈ ps, eval n = none := by
  induction ps with
  | nil => simp [firstResolved]
  | cons p rest ih =>
    cases he : eval p <;> simp [firstResolved,he,ih]

theorem finite_resolution_prefix {α : Type} (eval : Nat → Option α)
    (h : ∀ᶠ n in atTop, (eval n).isSome = true) :
    ∃ n p a, firstResolved eval (List.range (n+1)) = some (p,a) := by
  obtain ⟨n,hn⟩ := h.exists
  cases he : firstResolved eval (List.range (n+1)) with
  | none =>
    have he' := (first_resolved_none_iff _ _).mp he n (List.mem_range.mpr (Nat.lt_succ_self _))
    simp [he'] at hn
  | some pa => exact ⟨n,pa.1,pa.2,he⟩

end AxiomInfer.RMHMC

import AxiomInfer.SMC.AdaptiveDecision

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics Filter
open scoped Topology BigOperators

/-- The base weight represents one temperature-grid increment. Powers
represent larger jumps without an extra logarithm or division. -/
def annealPowerBox (a : RatInterval) : Nat → RatInterval
  | 0 => RatInterval.point 1
  | k+1 => (annealPowerBox a k).mul a

theorem anneal_power_sound (a : RatInterval) (x : ℝ) (h : Contains a.real x) (k : Nat) :
    Contains (annealPowerBox a k).real (x^k) := by
  induction k with
  | zero => simpa [annealPowerBox] using rat_point_sound 1
  | succ k ih => simpa only [annealPowerBox,pow_succ] using rat_mul_sound _ _ _ _ ih h

theorem anneal_power_tightens (a : Nat → RatInterval) (x : ℝ) (h : ResamplingTightens a x) (k : Nat) :
    ResamplingTightens (fun p => annealPowerBox (a p) k) (x^k) := by
  induction k with
  | zero => simp [ResamplingTightens,annealPowerBox,RatInterval.point]
  | succ k ih => simpa only [annealPowerBox,pow_succ] using resampling_product_tightens _ _ _ _ ih h

/-- Search in the supplied order, returning the first admissible jump.
Outer none means unresolved; some none means no candidate meets ESS.
An unresolved larger candidate may not be skipped. -/
def annealChoose (p n : Nat) (threshold : ℚ) (b : Fin n → RatInterval) : List Nat → Option (Option Nat)
  | [] => some none
  | k::ks => match essBoxChoice p n threshold (fun i => annealPowerBox (b i) k) with
    | none => none
    | some true => annealChoose p n threshold b ks
    | some false => some (some k)

noncomputable def idealAnnealChoose {n : Nat} (threshold : ℚ) (w : Fin n → ℝ) : List Nat → Option Nat := by
  classical
  exact List.find? (fun k => decide (¬ essBelow threshold (fun i => w i ^ k)))

theorem anneal_choose_sound (p n : Nat) (threshold : ℚ) (b : Fin n → RatInterval) (w : Fin n → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (ks : List Nat) (out : Option Nat)
    (h : annealChoose p n threshold b ks = some out) : out = idealAnnealChoose threshold w ks := by
  classical
  induction ks with
  | nil => simpa [annealChoose,idealAnnealChoose] using h.symm
  | cons k ks ih =>
    cases hc : essBoxChoice p n threshold (fun i => annealPowerBox (b i) k) with
    | none => simp [annealChoose,hc] at h
    | some c =>
      have hs := ess_box_choice_sound p n threshold _ (fun i => w i^k)
        (fun i => anneal_power_sound _ _ (hb i) k) c hc
      cases c with
      | false =>
        have hg : ¬ essBelow threshold (fun i => w i^k) := fun he => Bool.false_ne_true (hs.mpr he)
        simpa [annealChoose,hc,idealAnnealChoose,hg] using h.symm
      | true =>
        have hg := hs.mp rfl
        have ho := ih (by simpa [annealChoose,hc] using h)
        simpa [idealAnnealChoose,hg] using ho

theorem anneal_choose_eventually (n : Nat) (threshold : ℚ) (b : Nat → Fin n → RatInterval)
    (w : Fin n → ℝ) (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i)) (ks : List Nat)
    (ht : ∀ k ∈ ks, (∑ i,w i^k)*(∑ i,w i^k) ≠ (threshold : ℝ)*(∑ i,w i^k*w i^k)) :
    ∀ᶠ p in atTop, (annealChoose p n threshold (b p) ks).isSome = true := by
  induction ks with
  | nil => simp [annealChoose]
  | cons k ks ih =>
    have he := ess_box_choice_eventually n threshold (fun p i => annealPowerBox (b p i) k)
      (fun i => w i^k) (fun i => anneal_power_tightens _ _ (hb i) k) (ht k (by simp))
    filter_upwards [he,ih (fun j hj => ht j (by simp [hj]))] with p hp htail
    cases hc : essBoxChoice p n threshold (fun i => annealPowerBox (b p i) k) with
    | none => simp [hc] at hp
    | some c => cases c <;> simp [annealChoose,hc,htail]

/-- Test the largest integer jump first. No continuous root or monotone
ESS assumption is necessary, because the finite grid is enumerated. -/
def annealCandidates (K : Nat) : List Nat := (List.range' 1 K).reverse

theorem anneal_candidate_mem (K k : Nat) : k ∈ annealCandidates K ↔ 0 < k ∧ k ≤ K := by
  simp only [annealCandidates,List.mem_reverse,List.mem_range'_1]
  omega

theorem ideal_anneal_selected (n K : Nat) (threshold : ℚ) (w : Fin n → ℝ) (d : Nat)
    (h : idealAnnealChoose threshold w (annealCandidates K) = some d) :
    0 < d ∧ d ≤ K ∧ ¬ essBelow threshold (fun i => w i^d) := by
  classical
  unfold idealAnnealChoose at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  have hk := (anneal_candidate_mem K d).mp hm
  exact ⟨hk.1,hk.2,by simpa using hp⟩

/-- Freeze the independently selected step size. The last jump uses the
remainder, so the schedule cannot overshoot the terminal temperature.
A zero or absent jump is not a successful annealing plan. -/
def annealPartition (K d : Nat) : List Nat :=
  List.replicate (K/d) d ++ if K%d = 0 then [] else [K%d]

theorem anneal_partition_sum (K d : Nat) : (annealPartition K d).sum = K := by
  unfold annealPartition
  rw [List.sum_append,List.sum_replicate,nsmul_eq_mul]
  split <;> rename_i h
  · simp only [List.sum_nil,add_zero]
    have he := Nat.mod_add_div K d
    rw [h,zero_add,mul_comm] at he
    exact he
  · simp only [List.sum_cons,List.sum_nil,add_zero]
    rw [add_comm]
    exact Nat.mod_add_div' K d

theorem anneal_partition_positive (K d : Nat) (hd : 0 < d) : ∀ k ∈ annealPartition K d, 0 < k ∧ k ≤ d := by
  intro k hk
  unfold annealPartition at hk
  rcases List.mem_append.mp hk with h | h
  · have eq := List.eq_of_mem_replicate h
    subst k
    exact ⟨hd,le_rfl⟩
  · split at h
    · simp at h
    · rename_i hne
      simp only [List.mem_singleton] at h
      subst k
      exact ⟨Nat.pos_of_ne_zero hne,(Nat.mod_lt _ hd).le⟩

/-- A single pilot chooses a frozen grid schedule. No result is reported
if the pilot comparison is unresolved or no positive jump passes. -/
def annealPilotPlan (p n K : Nat) (threshold : ℚ) (b : Fin n → RatInterval) : Option (Option (List Nat)) :=
  (annealChoose p n threshold b (annealCandidates K)).map (Option.map (annealPartition K))

theorem anneal_pilot_plan_sound (p n K : Nat) (threshold : ℚ) (b : Fin n → RatInterval) (w : Fin n → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (plan : List Nat)
    (h : annealPilotPlan p n K threshold b = some (some plan)) :
    ∃ d, idealAnnealChoose threshold w (annealCandidates K) = some d ∧
      0 < d ∧ d ≤ K ∧ ¬ essBelow threshold (fun i => w i^d) ∧
      plan = annealPartition K d ∧ plan.sum = K ∧ (∀ k ∈ plan, 0 < k ∧ k ≤ d) := by
  unfold annealPilotPlan at h
  cases hc : annealChoose p n threshold b (annealCandidates K) with
  | none => simp [hc] at h
  | some out =>
    cases out with
    | none => simp [hc] at h
    | some d =>
      have hp : annealPartition K d = plan := by simpa [hc] using h
      have he := (anneal_choose_sound p n threshold b w hb _ _ hc).symm
      obtain ⟨hd,hK,hess⟩ := ideal_anneal_selected n K threshold w d he
      exact ⟨d,he,hd,hK,hess,hp.symm,hp ▸ anneal_partition_sum K d,hp ▸ anneal_partition_positive K d hd⟩

end AxiomInfer.SMC

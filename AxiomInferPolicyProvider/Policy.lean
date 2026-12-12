import AxiomInfer.MCMC.RMHMC.GuardedRun
import AxiomInferPolicyProvider.Execution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

/-- Numerical search is free to vary its local domains and precision, but
an accepted result must identify the fixed mathematical branch. -/
theorem local_step_matches_policy {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (z : Phase (Vec d)) (hz : z ∈ b.admitted)
    (s : LocalStep force velocity eps z) (hk : s.half ∈ b.kickRegion)
    (hd : s.position ∈ b.driftRegion) :
    s.half = b.half z ∧ s.position = b.position z ∧ s.output = b.step z := by
  have hh := b.kickUnique z hz s.half hk (b.half z) (interior_subset (b.kickInterior z hz)) s.kick (b.kick z hz)
  have hs : driftMap velocity eps z.1 (b.half z) s.position = s.position := by
    rw [← hh]
    exact s.drift
  have hp := b.driftUnique z hz s.position hd (b.position z) (interior_subset (b.driftInterior z hz)) hs (b.drift z hz)
  refine ⟨hh,hp,?_⟩
  rw [stable_branch_step_on b hz]
  apply Prod.ext
  · exact hp
  · funext i
    change s.half i - eps/2 * force s.position s.half i =
      b.half z i - eps/2 * force (b.position z) (b.half z) i
    rw [hh,hp]

/-- Only semantic soundness is required of the adaptive numerical search;
its failure or its choice of search radius is not part of the ideal guard. -/
def LocalBoxStepOracle {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ)
    (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d))) : Prop :=
  ∀ a z out, phaseContains a z → S a = some out →
    ∃ s : LocalStep force velocity eps z, boxContains out.1 s.half ∧ phaseContains out.2 s.output

theorem policy_box_step_sound {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps)
    (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d))) (hS : LocalBoxStepOracle force velocity eps S)
    (K D : BoxVec d) (hk : rootDomain K ⊆ b.kickRegion) (hd : rootDomain D ⊆ b.driftRegion)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (ho : policyBoxStep S K D O a = some out) :
    z ∈ b.admitted ∧ phaseContains out (b.step z) ∧ HMC.flip (b.step z) ∈ b.admitted ∧
      b.step (HMC.flip (b.step z)) = HMC.flip z := by
  by_cases h : O a = some true
  · have hz := (hO a z true ha h).mp rfl
    cases hs : S a with
    | none => simp [policyBoxStep,h,hs] at ho
    | some r =>
      by_cases hcheck : boxSubset r.1 K = true ∧ boxSubset r.2.1 D = true ∧
          O (boxFlip r.2) = some true ∧ boxSubset (fun i => (r.1 i).neg) K = true ∧ boxSubset a.1 D = true
      · have he : r.2 = out := by simpa [policyBoxStep,h,hs,hcheck] using ho
        obtain ⟨s,hh,hout⟩ := hS a z r ha hs
        obtain ⟨hm,_,heq⟩ := local_step_matches_policy b z hz s
          (hk (box_subset_sound _ _ _ hcheck.1 hh)) (hd (box_subset_sound _ _ _ hcheck.2.1 hout.1))
        rw [heq] at hout
        have hr := (hO _ _ true (box_flip_sound _ _ hout) hcheck.2.2.1).mp rfl
        have hneg : -b.half z ∈ b.kickRegion := by
          apply hk
          apply box_subset_sound _ _ _ hcheck.2.2.2.1
          rw [← hm]
          exact fun i => rat_neg_sound _ _ (hh i)
        have hpos : z.1 ∈ b.driftRegion := hd (box_subset_sound _ _ _ hcheck.2.2.2.2 ha.1)
        exact ⟨hz,he ▸ hout,hr,stable_step_round_trip b z hz even odd hr hneg hpos⟩
      · simp [policyBoxStep,h,hs,hcheck] at ho
  · simp [policyBoxStep,h] at ho

theorem policy_box_run_sound {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps)
    (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d))) (hS : LocalBoxStepOracle force velocity eps S)
    (K D : BoxVec d) (hk : rootDomain K ⊆ b.kickRegion) (hd : rootDomain D ⊆ b.driftRegion)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (n : Nat) (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (ho : policyBoxRun S K D O n a = some out) :
    z ∈ stableRunDomain b n ∧ phaseContains out (stableRun b n z) ∧
      HMC.flip (stableRun b n z) ∈ stableRunDomain b n ∧ stableRun b n (HMC.flip (stableRun b n z)) = HMC.flip z := by
  induction n generalizing out with
  | zero =>
    have he : a = out := Option.some.inj ho
    subst out
    exact ⟨Set.mem_univ _,ha,Set.mem_univ _,rfl⟩
  | succ n ih =>
    cases hp : policyBoxRun S K D O n a with
    | none => simp [policyBoxRun,hp] at ho
    | some prev =>
      obtain ⟨hDom,hPrev,hRev,hRound⟩ := ih prev hp
      have hs : policyBoxStep S K D O prev = some out := by simpa [policyBoxRun,hp] using ho
      obtain ⟨hD,hOut,hRD,hBack⟩ := policy_box_step_sound b S hS K D hk hd O hO even odd prev out (stableRun b n z) hPrev hs
      refine ⟨⟨hDom,hD⟩,hOut,?_,?_⟩
      · change HMC.flip (b.step (stableRun b n z)) ∈ stableRunDomain b (n+1)
        rw [Nat.add_comm n 1,stable_run_domain_add]
        refine ⟨⟨Set.mem_univ _,hRD⟩,?_⟩
        change b.step (HMC.flip (b.step (stableRun b n z))) ∈ stableRunDomain b n
        rwa [hBack]
      · change stableRun b (n+1) (HMC.flip (b.step (stableRun b n z))) = HMC.flip z
        rw [Nat.add_comm n 1,stable_run_add]
        change stableRun b n (b.step (HMC.flip (b.step (stableRun b n z)))) = HMC.flip z
        rwa [hBack]

theorem policy_box_probe_sound {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps)
    (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d))) (hS : LocalBoxStepOracle force velocity eps S)
    (K D : BoxVec d) (hk : rootDomain K ⊆ b.kickRegion) (hd : rootDomain D ⊆ b.driftRegion)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (n : Nat) (a : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (out : Option (Phase (BoxVec d))) (ho : policyBoxProbe S K D O n a = some out) :
    match out with
    | none => z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n)
    | some candidate => z ∈ roundTripDomain (stableProposal b n) (stableRunDomain b n) ∧
        phaseContains candidate (stableProposal b n z) := by
  by_cases hx : n ≠ 0 ∧ O a = some false
  · have he : none = out := by simpa [policyBoxProbe,hx] using ho
    subst out
    have hz : z ∉ b.admitted := fun hz => Bool.false_ne_true ((hO a z false ha hx.2).mpr hz)
    intro hg
    have hDom := hg.1
    cases n with
    | zero => exact hx.1 rfl
    | succ n =>
      rw [Nat.add_comm n 1,stable_run_domain_add] at hDom
      exact hz hDom.1.2
  · cases hr : policyBoxRun S K D O n a with
    | none => simp [policyBoxProbe,hx,hr] at ho
    | some run =>
      have he : some (boxFlip run) = out := by simpa [policyBoxProbe,hx,hr] using ho
      subst out
      obtain ⟨hDom,hRun,hRev,hBack⟩ := policy_box_run_sound b S hS K D hk hd O hO even odd n a run z ha hr
      refine ⟨⟨hDom,hRev,?_⟩,box_flip_sound _ _ hRun⟩
      change HMC.flip (stableRun b n (HMC.flip (stableRun b n z))) = z
      rw [hBack,flip_involutive]

theorem policy_box_transition_sound {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps)
    (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d))) (hS : LocalBoxStepOracle force velocity eps S)
    (K D : BoxVec d) (hk : rootDomain K ⊆ b.kickRegion) (hd : rootDomain D ⊆ b.driftRegion)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → Option RatInterval) (hE : PartialEnergyOracle H E)
    (n : Nat) (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (u : RatInterval) (r : ℝ) (hu : Contains u.real r)
    (ho : policyBoxTransition S K D O E n a u = some out) :
    phaseContains out (guardedReference b n H z r) := by
  cases hp : policyBoxProbe S K D O n a with
  | none => simp [policyBoxTransition,hp,partialGuardedFinish] at ho
  | some probe =>
    have hs := policy_box_probe_sound b S hS K D hk hd O hO even odd n a z ha probe hp
    cases probe with
    | none =>
      have he : a = out := by simpa [policyBoxTransition,hp,partialGuardedFinish] using ho
      rw [← he]
      unfold guardedReference
      rw [guarded_proposal_not_mem _ _ hs]
      simpa using ha
    | some candidate =>
      have he : partialGuardedFinish E a u (some (some candidate)) = some out := by
        simpa [policyBoxTransition,hp] using ho
      unfold guardedReference
      rw [guarded_proposal_mem _ _ hs.1]
      exact partial_guarded_finish_sound E H hE a candidate out z (stableProposal b n z) u r ha hs.2 hu he

end AxiomInfer.Provider

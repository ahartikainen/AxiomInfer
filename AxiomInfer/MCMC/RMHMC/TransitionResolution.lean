import AxiomInfer.MCMC.RMHMC.GuardExclusion
import AxiomInfer.MCMC.RMHMC.TransitionFinish

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

/-- `some none` is a certified mathematical exclusion; outer `none` is
unresolved. Positive certificates prove the entire reverse trajectory by
per-step uniqueness, rather than approximate round-trip equality. -/
def guardedProposalBox {d : Nat} (p n : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool)
    (a : Phase (BoxVec d)) : Option (Option (Phase (BoxVec d))) :=
  match reversibleBoxRun p eps F V Jk Jd c O n a with
  | some run => some (some (boxFlip run))
  | none => if guardExclusion p n eps F V Jk Jd c O a then some none else none

theorem guarded_proposal_box_sound {d : Nat} (p n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (out : Option (Phase (BoxVec d))) (ho : guardedProposalBox p n eps F V Jk Jd c O a = some out) :
    match out with
    | none => z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n)
    | some candidate => z ∈ roundTripDomain (stableProposal b n) (stableRunDomain b n) ∧
        phaseContains candidate (stableProposal b n z) := by
  cases hr : reversibleBoxRun p eps F V Jk Jd c O n a with
  | none =>
    by_cases he : guardExclusion p n eps F V Jk Jd c O a = true
    · have h : none = out := by simpa [guardedProposalBox,hr,he] using ho
      subst out
      exact guard_exclusion_sound p n eps force velocity b F V Jk Jd hF hV c hk hd O hO a z ha he
    · simp [guardedProposalBox,hr,he] at ho
  | some run =>
    have he : some (boxFlip run) = out := by simpa [guardedProposalBox,hr] using ho
    subst out
    obtain ⟨hDom,hRun,hRev,hBack⟩ := reversible_box_run_sound p eps force velocity b F V Jk Jd hF hV c hk hd O hO even odd n a run z ha hr
    refine ⟨⟨hDom,hRev,?_⟩,box_flip_sound _ _ hRun⟩
    change HMC.flip (stableRun b n (HMC.flip (stableRun b n z))) = z
    rw [hBack,flip_involutive]

def ratGuardedTransition {d : Nat} (p n : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool) (E : Phase (BoxVec d) → RatInterval)
    (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  ratGuardedFinish E a u (guardedProposalBox p n eps F V Jk Jd c O a)

/-- The rational comparison now refines the actual guarded MH reference
on a complete trajectory, not a separately supplied energy pair. -/
theorem rat_guarded_transition_sound {d : Nat} (p n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → RatInterval) (hE : EnergyOracle H E)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (u : RatInterval) (ur : ℝ)
    (ha : phaseContains a z) (hu : Contains u.real ur) (ho : ratGuardedTransition p n eps F V Jk Jd c O E a u = some out) :
    phaseContains out (guardedReference b n H z ur) := by
  cases hp : guardedProposalBox p n eps F V Jk Jd c O a with
  | none => simp [ratGuardedTransition,ratGuardedFinish,hp] at ho
  | some probe =>
    have hs := guarded_proposal_box_sound p n eps force velocity b F V Jk Jd hF hV c hk hd O hO even odd a z ha probe hp
    cases probe with
    | none =>
      have he : a = out := by simpa [ratGuardedTransition,ratGuardedFinish,hp] using ho
      subst out
      unfold guardedReference
      rw [guarded_proposal_not_mem _ _ hs]
      simpa using ha
    | some candidate =>
      obtain ⟨hg,hc⟩ := hs
      unfold guardedReference
      rw [guarded_proposal_mem _ _ hg]
      exact rat_guarded_finish_admitted_sound E H a candidate out z (stableProposal b n z) u ur ha hc hu
        (hE a z ha) (hE candidate _ hc) (by simpa [ratGuardedTransition,hp] using ho)

/-- One complete precision attempt, with a fixed mathematical trajectory
and log-uniform draw represented by potentially different enclosures. -/
structure GuardedAttempt (d : Nat) where
  forceBox : BoxVec d → BoxVec d → Option (BoxVec d)
  velocityBox : BoxVec d → BoxVec d → Option (BoxVec d)
  kickJacobian : BoxJacobian d
  driftJacobian : BoxJacobian d
  plan : FixedBranchPlan d
  domain : Phase (BoxVec d) → Option Bool
  energy : Phase (BoxVec d) → RatInterval
  initial : Phase (BoxVec d)
  logUniform : RatInterval

def GuardedAttempt.run {d : Nat} (a : GuardedAttempt d) (p n : Nat) (eps : ℚ) : Option (Phase (BoxVec d)) :=
  ratGuardedTransition p n eps a.forceBox a.velocityBox a.kickJacobian a.driftJacobian
    a.plan a.domain a.energy a.initial a.logUniform

/-- Soundness of each attempt ties the root regions and draw to the same
exact branch. The precision schedule cannot change the ideal policy. -/
def GuardedAttempt.Sound {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℚ}
    (a : GuardedAttempt d) (b : StableBranch force velocity (eps : ℝ))
    (H : Phase (Vec d) → ℝ) (z : Phase (Vec d)) (u : ℝ) : Prop :=
  RootOracle force a.forceBox ∧ RootOracle velocity a.velocityBox ∧
  b.kickRegion = rootDomain a.plan.kick.domain ∧ b.driftRegion = rootDomain a.plan.drift.domain ∧
  BranchDomainOracle b.admitted a.domain ∧ EnergyOracle H a.energy ∧
  phaseContains a.initial z ∧ Contains a.logUniform.real u

def ratGuardedSearch {d : Nat} (n : Nat) (eps : ℚ) (attempt : Nat → GuardedAttempt d) (ps : List Nat) :
    Option (Nat × Phase (BoxVec d)) := guardedPrecisionSearch (fun p => (attempt p).run p n eps) ps

theorem rat_guarded_search_sound {d : Nat} (n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (H : Phase (Vec d) → ℝ) (z : Phase (Vec d)) (u : ℝ)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (attempt : Nat → GuardedAttempt d) (ps : List Nat) (h : ∀ p ∈ ps, (attempt p).Sound b H z u)
    (p : Nat) (out : Phase (BoxVec d)) (ho : ratGuardedSearch n eps attempt ps = some (p,out)) :
    phaseContains out (guardedReference b n H z u) := by
  obtain ⟨hm,he⟩ := guarded_precision_search_sound (fun p => (attempt p).run p n eps) ps p out ho
  let a := attempt p
  obtain ⟨hF,hV,hk,hd,hO,hE,ha,hu⟩ := h p hm
  exact rat_guarded_transition_sound p n eps force velocity b a.forceBox a.velocityBox a.kickJacobian a.driftJacobian
    hF hV a.plan hk hd a.domain hO even odd H a.energy hE a.initial out z a.logUniform u ha hu he

end AxiomInfer.RMHMC

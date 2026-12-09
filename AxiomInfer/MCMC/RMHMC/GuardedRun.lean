import AxiomInfer.MCMC.RMHMC.GuardedNumerical
import AxiomInfer.MCMC.HMC.GeneratedKernel

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem stable_run_add {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n m : Nat) (z : Phase (Vec d)) :
    stableRun b (n+m) z = stableRun b m (stableRun b n z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ]; change b.step (stableRun b (n+m) z) = b.step (stableRun b m (stableRun b n z)); rw [ih]

theorem stable_run_domain_add {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n m : Nat) (z : Phase (Vec d)) :
    z ∈ stableRunDomain b (n+m) ↔ z ∈ stableRunDomain b n ∧ stableRun b n z ∈ stableRunDomain b m := by
  induction m with
  | zero => simp [stableRunDomain]
  | succ m ih =>
    rw [Nat.add_succ]
    change (z ∈ stableRunDomain b (n+m) ∧ stableRun b (n+m) z ∈ b.admitted) ↔
      (z ∈ stableRunDomain b n ∧ (stableRun b n z ∈ stableRunDomain b m ∧ stableRun b m (stableRun b n z) ∈ b.admitted))
    rw [ih,stable_run_add]
    tauto

def reversibleBoxRun {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool) : Nat → Phase (BoxVec d) → Option (Phase (BoxVec d))
  | 0,a => some a
  | n+1,a => do
    let prev ← reversibleBoxRun p eps F V Jk Jd c O n a
    reversibleBoxStep p eps F V Jk Jd c O prev

/-- Per-step reverse-root inclusion proves reversibility of the complete
fixed-length trajectory, with every reverse pre-step state admissible.
Only the forward solve is needed; no approximate endpoint equality or
extra reverse root solve is used. -/
theorem reversible_box_run_sound {d : Nat} (p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (n : Nat) (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (ho : reversibleBoxRun p eps F V Jk Jd c O n a = some out) :
    z ∈ stableRunDomain b n ∧ phaseContains out (stableRun b n z) ∧
      HMC.flip (stableRun b n z) ∈ stableRunDomain b n ∧ stableRun b n (HMC.flip (stableRun b n z)) = HMC.flip z := by
  induction n generalizing out with
  | zero =>
    have he : a = out := Option.some.inj ho
    subst out
    exact ⟨Set.mem_univ _,ha,Set.mem_univ _,rfl⟩
  | succ n ih =>
    cases hp : reversibleBoxRun p eps F V Jk Jd c O n a with
    | none => simp [reversibleBoxRun,hp] at ho
    | some prev =>
      obtain ⟨hDom,hPrev,hRev,hRound⟩ := ih prev hp
      have hs : reversibleBoxStep p eps F V Jk Jd c O prev = some out := by simpa [reversibleBoxRun,hp] using ho
      obtain ⟨hD,hOut,hRD,hBack⟩ := reversible_box_step_sound p eps force velocity b F V Jk Jd hF hV c hk hd O hO even odd prev out (stableRun b n z) hPrev hs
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

noncomputable def guardedReference {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (z : Phase (Vec d)) (u : ℝ) : Phase (Vec d) :=
  let candidate := guardedProposal (stableProposal b n) (stableRunDomain b n) z
  if u ≤ min 0 (H z-H candidate) then candidate else z

/-- Numerical reference with exact mathematical exclusion and numerical
ambiguity kept separate. An initial domain exclusion is a legitimate
hold for a nonempty trajectory. Any other unresolved check returns none. -/
def guardedBoxTransition {d : Nat} (p n : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool)
    (H : Phase (BoxVec d) → RatInterval) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  if n ≠ 0 ∧ O a = some false then some a else do
    let run ← reversibleBoxRun p eps F V Jk Jd c O n a
    let candidate := boxFlip run
    match gridMH (u.toGrid p) ((H a).toGrid p) ((H candidate).toGrid p) with
    | .accept => some candidate
    | .reject => some a
    | .ambiguous => none

/-- Same exact guarded MH reference and same original log-uniform draw.
In particular, failed interval or root certificates are not interpreted
as rejections; no change in numerical precision changes the ideal guard. -/
theorem guarded_box_transition_sound {d : Nat} (p n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → RatInterval) (hE : EnergyOracle H E)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (u : RatInterval) (ur : ℝ)
    (ha : phaseContains a z) (hu : Contains u.real ur) (ho : guardedBoxTransition p n eps F V Jk Jd c O E a u = some out) :
    phaseContains out (guardedReference b n H z ur) := by
  by_cases h : n ≠ 0 ∧ O a = some false
  · have hn := h.1
    have hz : z ∉ b.admitted := fun hz => Bool.false_ne_true ((hO a z false ha h.2).mpr hz)
    have hDom : z ∉ stableRunDomain b n := by
      cases n with
      | zero => contradiction
      | succ n =>
        rw [Nat.add_comm n 1,stable_run_domain_add]
        exact fun hh => hz hh.1.2
    have hnot : z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n) := fun hz => hDom hz.1
    have he : a = out := by simpa [guardedBoxTransition,h] using ho
    rw [← he]
    unfold guardedReference
    rw [guarded_proposal_not_mem _ _ hnot]
    simpa using ha
  · have ho' : (do
        let run ← reversibleBoxRun p eps F V Jk Jd c O n a
        let candidate := boxFlip run
        match gridMH (u.toGrid p) ((E a).toGrid p) ((E candidate).toGrid p) with
        | .accept => some candidate | .reject => some a | .ambiguous => none) = some out := by
      simpa [guardedBoxTransition,h] using ho
    cases hr : reversibleBoxRun p eps F V Jk Jd c O n a with
    | none => simp [hr] at ho'
    | some run =>
      obtain ⟨hDom,hRun,hRev,hBack⟩ := reversible_box_run_sound p eps force velocity b F V Jk Jd hF hV c hk hd O hO even odd n a run z ha hr
      let zr := stableProposal b n z
      have hg : z ∈ roundTripDomain (stableProposal b n) (stableRunDomain b n) := by
        refine ⟨hDom,hRev,?_⟩
        change HMC.flip (stableRun b n (HMC.flip (stableRun b n z))) = z
        rw [hBack,flip_involutive]
      have hc : phaseContains (boxFlip run) zr := box_flip_sound _ _ hRun
      have hU := rat_to_grid_sound p u ur hu
      have hA := rat_to_grid_sound p (E a) (H z) (hE a z ha)
      have hB := rat_to_grid_sound p (E (boxFlip run)) (H zr) (hE _ _ hc)
      simp only [hr,Option.bind_some] at ho'
      unfold guardedReference
      rw [guarded_proposal_mem _ _ hg]
      cases hd' : gridMH (u.toGrid p) ((E a).toGrid p) ((E (boxFlip run)).toGrid p) with
      | accept =>
        have hp := grid_mh_accept_sound p _ _ _ _ _ _ hU hA hB hd'
        have he : boxFlip run = out := by simpa [hd'] using ho'
        rw [← he,if_pos hp]
        exact hc
      | reject =>
        have hp := grid_mh_reject_sound p _ _ _ _ _ _ hU hA hB hd'
        have he : a = out := by simpa [hd'] using ho'
        rw [← he,if_neg (not_le_of_gt hp)]
        exact ha
      | ambiguous => simp [hd'] at ho'

/-- Actual ideal phase transition uses the same uniform draw as the
interval implementation; its pushforward is the guarded MH kernel. -/
theorem guarded_uniform_phase_law {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H)
    (c : ℝ) (hc : 0 < c) (z : Phase (Vec d)) :
    openUniform.map (fun u => guardedReference b n H z (Real.log u)) =
      Continuous.involutiveMH (boltzmannWeight H c) (boltzmann_measurable H hH c)
        (guardedProposal (stableProposal b n) (stableRunDomain b n))
        (guarded_proposal_measurable _ _ (stable_proposal_measurable b n) (stable_run_domain_measurable b n)) z := by
  let T := guardedProposal (stableProposal b n) (stableRunDomain b n)
  let a := Real.exp (min 0 (H z-H (T z)))
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
  have he : (fun u => guardedReference b n H z (Real.log u)) =ᵐ[openUniform]
      (fun u => if u ≤ a then T z else z) := by
    filter_upwards [log_uniform_branch_ae (min 0 (H z-H (T z))) (min_le_left _ _)] with u hu
    change (if Real.log u ≤ min 0 (H z-H (T z)) then T z else z) = _
    by_cases h : u ≤ a
    · rw [if_pos (hu.mpr h),if_pos h]
    · rw [if_neg (fun h' => h (hu.mp h')),if_neg h]
  rw [Measure.map_congr he,uniform_branch_law _ _ _ ha0 ha1]
  unfold Continuous.involutiveMH Continuous.moveOrHold
  change _ = Continuous.involutiveAcceptance (boltzmannWeight H c) T z • Measure.dirac (T z) +
    (1-Continuous.involutiveAcceptance (boltzmannWeight H c) T z) • Measure.dirac z
  rw [boltzmann_acceptance_log H c hc T z]
  rfl

/-- The selected local-branch proposal, its Metropolis law, and the dense
normalized conditional Gaussian give a position-invariant kernel. The
force and velocity contracts must describe the intended Hamiltonian for
an efficient RMHMC trajectory; invariance itself follows from the actual
volume-preserving guarded proposal and its energy correction. -/
theorem stable_guarded_dense_position_invariant {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (model : Model d) (hm : Measurable model.logDensity)
    (alpha : ℝ) (ha : 0 < alpha) (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)]
    (he : Measurable (energy model (denseSoftAbsOps alpha B lambda))) :
    (conditionalPositionKernel (denseMomentumKernel alpha ha B lambda)
      (Continuous.involutiveMH (boltzmannWeight (energy model (denseSoftAbsOps alpha B lambda)) (c*gaussianPhaseConstant d))
        (boltzmann_measurable _ he _) (guardedProposal (stableProposal b n) (stableRunDomain b n))
        (guarded_proposal_measurable _ _ (stable_proposal_measurable b n) (stable_run_domain_measurable b n)))).Invariant (targetLaw model c) := by
  letI := dense_momentum_kernel_markov alpha ha B lambda hB hl
  apply conditional_position_invariant
  rw [dense_joint_law model hm alpha ha B lambda hB hl c hc]
  exact stable_guarded_invariant b n _ he _

end AxiomInfer.RMHMC

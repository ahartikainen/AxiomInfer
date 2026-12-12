import AxiomInferCompletionProvider.Progress
import AxiomInferPositionProvider
import AxiomInfer.MCMC.RMHMC.GuardExclusion

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory Filter Set

/-- Use the initialized policy's exact regions and contraction limits.
Only the finite iteration budget is allowed to change. -/
def completionFixedPlan {d : Nat} (policy : RMUniformPolicy d) (iterations : Nat) : FixedBranchPlan d :=
  ⟨⟨policy.kick.domain,policy.kick.contraction,iterations⟩,
   ⟨policy.drift.domain,policy.drift.contraction,iterations⟩⟩

/-- A positive matched-trajectory certificate is tried first. If that
fails, the older fixed-branch exclusion oracle can certify a later
forward/reverse domain exit or a strictly non-returning round trip. -/
def rmCompletionProbe {d : Nat} (c : RMRootConfig d) (policy : RMUniformPolicy d)
    (kr dr : List ℚ) (iterations n : Nat) (a : Phase (BoxVec d)) : Option (Option (Phase (BoxVec d))) :=
  completionProbe (policyBoxProbe (rmPolicyStepOracle c policy.eps kr dr iterations)
    policy.kick.domain policy.drift.domain (classifyPhaseDomain policy.admission) n a)
    (fun _ => guardExclusion c.bits n policy.eps c.force c.velocity (rmKickJacobian c policy.eps)
      (rmDriftJacobian c policy.eps) (completionFixedPlan policy iterations) (classifyPhaseDomain policy.admission) a)

theorem rm_completion_probe_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hm : ∀ q, DifferentiableAt ℝ s.metric q)
    (policy : RMUniformPolicy d) (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (kr dr : List ℚ) (iterations n : Nat)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (hz : phaseContains a z)
    (out : Option (Phase (BoxVec d))) (ho : rmCompletionProbe c policy kr dr iterations n a = some out) :
    match out with
    | none => z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n)
    | some candidate => z ∈ roundTripDomain (stableProposal b n) (stableRunDomain b n) ∧
        phaseContains candidate (stableProposal b n z) := by
  have hO : BranchDomainOracle b.admitted (classifyPhaseDomain policy.admission) := by
    rw [ha]
    exact classify_phase_domain_sound _
  unfold rmCompletionProbe at ho
  -- Keep the nondependent predicate produced by completion_probe_sound
  -- separate from the theorem goal, whose matcher also generalizes ho.
  have hs := completion_probe_sound
    (policyBoxProbe (rmPolicyStepOracle c policy.eps kr dr iterations)
      policy.kick.domain policy.drift.domain (classifyPhaseDomain policy.admission) n a)
    (fun _ => guardExclusion c.bits n policy.eps c.force c.velocity (rmKickJacobian c policy.eps)
      (rmDriftJacobian c policy.eps) (completionFixedPlan policy iterations) (classifyPhaseDomain policy.admission) a)
    (fun res => match res with
      | none => z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n)
      | some candidate => z ∈ roundTripDomain (stableProposal b n) (stableRunDomain b n) ∧
          phaseContains candidate (stableProposal b n z))
    (by
      intro res hr
      have hp := policy_box_probe_sound b _ (rm_policy_step_oracle_sound s c hc hm policy.eps kr dr iterations)
        policy.kick.domain policy.drift.domain (by rw [hk]) (by rw [hd]) _ hO
        (provider_force_even s) (provider_velocity_odd s) n a z hz res hr
      cases res <;> exact hp)
    (by
      intro he
      exact guard_exclusion_sound c.bits n policy.eps s.force s.velocity b c.force c.velocity
        (rmKickJacobian c policy.eps) (rmDriftJacobian c policy.eps) (rm_config_force_sound s c hc)
        (rm_config_velocity_sound s c hc) (completionFixedPlan policy iterations) hk hd _ hO a z hz he)
    out ho
  cases out <;> exact hs

def rmCompletionTransition {d : Nat} (c : RMRootConfig d) (policy : RMUniformPolicy d)
    (kr dr : List ℚ) (iterations n : Nat) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  partialGuardedFinish (rmPolicyEnergy c) a u (rmCompletionProbe c policy kr dr iterations n a)

theorem rm_completion_transition_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hm : ∀ q, DifferentiableAt ℝ s.metric q)
    (policy : RMUniformPolicy d) (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (kr dr : List ℚ) (iterations n : Nat)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (hz : phaseContains a z)
    (u : RatInterval) (r : ℝ) (hu : Contains u.real r)
    (ho : rmCompletionTransition c policy kr dr iterations n a u = some out) :
    phaseContains out (guardedReference b n (RMHMC.energy model s.metricOps) z r) := by
  cases hp : rmCompletionProbe c policy kr dr iterations n a with
  | none => simp [rmCompletionTransition,hp,partialGuardedFinish] at ho
  | some probe =>
    have hs := rm_completion_probe_sound s c hc hm policy b ha hk hd kr dr iterations n a z hz probe hp
    cases probe with
    | none =>
      have he : a = out := by simpa [rmCompletionTransition,hp,partialGuardedFinish] using ho
      rw [← he]
      unfold guardedReference
      rw [guarded_proposal_not_mem _ _ hs]
      simpa using hz
    | some candidate =>
      have he : partialGuardedFinish (rmPolicyEnergy c) a u (some (some candidate)) = some out := by
        simpa [rmCompletionTransition,hp] using ho
      unfold guardedReference
      rw [guarded_proposal_mem _ _ hs.1]
      exact partial_guarded_finish_sound _ _ (rm_policy_energy_sound s c hc) a candidate out z
        (stableProposal b n z) u r hz hs.2 hu he

/-- The new fallback uses the same fixed policy, Gaussian tape, and log
acceptance draw as the audited capped position kernel. -/
def providerCompletionBox {d : Nat} (c : RMRootConfig d) (policy : RMUniformPolicy d)
    (kr dr : List ℚ) (iterations n : Nat) (q : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) (u : RatInterval) : Option (BoxVec d) :=
  completionPositionFinish q (providerMomentumRefreshBox c q draws)
    (fun p => rmCompletionTransition c policy kr dr iterations n (q,p) u)

theorem provider_completion_box_sound {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hm : ∀ q, DifferentiableAt ℝ s.metric q)
    (policy : RMUniformPolicy d) (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (kr dr : List ℚ) (iterations n : Nat)
    (qb out : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → Fin k → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (ht : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (List.ofFn (rs i)))
    (u : RatInterval) (r : ℝ) (hu : Contains u.real (Real.log r))
    (ho : providerCompletionBox c policy kr dr iterations n qb bs u = some out) :
    boxContains out (providerCappedPosition s b n q (rawPairs rs,r)) := by
  classical
  cases hg : providerMomentumRefreshBox c qb bs with
  | none => simp [providerCompletionBox,completionPositionFinish,hg] at ho
  | some res =>
    have he := provider_momentum_refresh_sound s c hc qb q hq bs _ ht res hg
    rw [provider_raw_momentum_eq s q rs hr] at he
    by_cases h : rawPairs rs ∈ allGaussianSuccess d k
    · rw [ite_eq_left h] at he
      cases he with
      | some hp =>
        rename_i mom
        cases hstep : rmCompletionTransition c policy kr dr iterations n (qb,mom) u with
        | none => simp [providerCompletionBox,completionPositionFinish,hg,hstep] at ho
        | some a =>
          have heq : a.1 = out := by simpa [providerCompletionBox,completionPositionFinish,hg,hstep] using ho
          have hs := rm_completion_transition_sound s c hc hm policy b ha hk hd kr dr iterations n
            (qb,mom) a (q,providerPairMomentum s q (rawPairs rs)) ⟨hq,hp⟩ u (Real.log r) hu hstep
          rw [← heq,providerCappedPosition,ite_eq_left h]
          exact hs.1
    · rw [ite_eq_right h] at he
      cases he
      have heq : qb = out := by simpa [providerCompletionBox,completionPositionFinish,hg] using ho
      rw [← heq,providerCappedPosition,ite_eq_right h]
      exact hq

def RMPositionAttempt.runCompletion {d : Nat} (a : RMPositionAttempt d) (policy : RMUniformPolicy d) (n : Nat) : Option (BoxVec d) :=
  providerCompletionBox a.config policy a.kickRadii a.driftRadii a.iterations n a.position a.draws a.logUniform

def providerCompletionSearch {d : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : Nat → RMPositionAttempt d) (precisions : List Nat) : Option (Nat × BoxVec d) :=
  positionPrecisionSearch (fun p => (attempt p).runCompletion policy n) precisions

theorem provider_completion_search_sound {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) (policy : RMUniformPolicy d)
    (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (n : Nat) (q : Vec d)
    (rs : Fin d → Fin k → GaussianDraw ℝ) (hr : ∀ i j, ValidGaussianDraw (rs i j)) (r : ℝ)
    (attempt : Nat → RMPositionAttempt d) (precisions : List Nat)
    (hv : ∀ p, (attempt p).config.Valid s)
    (hq : ∀ p, boxContains (attempt p).position q)
    (ht : ∀ p i, List.Forall₂ GaussianDrawContains ((attempt p).draws i) (List.ofFn (rs i)))
    (hu : ∀ p, Contains (attempt p).logUniform.real (Real.log r))
    (p : Nat) (out : BoxVec d) (ho : providerCompletionSearch policy n attempt precisions = some (p,out)) :
    boxContains out (providerCappedPosition s b n q (rawPairs rs,r)) := by
  obtain ⟨_,hs⟩ := position_precision_search_selected _ _ _ _ ho
  exact provider_completion_box_sound s (attempt p).config (hv p) hm policy b ha hk hd
    (attempt p).kickRadii (attempt p).driftRadii (attempt p).iterations n (attempt p).position out q (hq p)
    (attempt p).draws rs hr (ht p) (attempt p).logUniform r (hu p) hs

/-- Conditional almost-sure numerical resolution for a fixed Gaussian
tape and the independent continuous acceptance draw. The precision
schedule is not allowed to inspect the acceptance draw except to enclose
its logarithm. The hypotheses require progress of the actual refresh,
proposal certificates and energy evaluations, not just soundness. -/
theorem provider_completion_search_ae {d : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : Nat → RMPositionAttempt d) (u : ℝ → Nat → RatInterval)
    (h : (∀ᶠ p in atTop, providerMomentumRefreshBox (attempt p).config (attempt p).position (attempt p).draws = some none) ∨
      ∃ mom : Nat → BoxVec d,
        (∀ᶠ p in atTop, providerMomentumRefreshBox (attempt p).config (attempt p).position (attempt p).draws = some (some (mom p))) ∧
        PartialFinishProgress (fun p => rmPolicyEnergy (attempt p).config) (fun p => ((attempt p).position,mom p))
          (fun p => rmCompletionProbe (attempt p).config policy (attempt p).kickRadii (attempt p).driftRadii
            (attempt p).iterations n ((attempt p).position,mom p)))
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r)) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∃ k p out,
      providerCompletionSearch policy n (fun j => {(attempt j) with logUniform := u r j}) (List.range (k+1)) = some (p,out) := by
  apply completion_position_finite_ae (fun p => (attempt p).position)
    (fun p => providerMomentumRefreshBox (attempt p).config (attempt p).position (attempt p).draws)
    (fun p m r => rmCompletionTransition (attempt p).config policy (attempt p).kickRadii (attempt p).driftRadii
      (attempt p).iterations n ((attempt p).position,m) (u r p))
  rcases h with he | ⟨mom,hr,hp⟩
  · exact Or.inl he
  · exact Or.inr ⟨mom,hr,completion_partial_finish_ae _ _ _ u hp hu⟩

end AxiomInfer.Provider

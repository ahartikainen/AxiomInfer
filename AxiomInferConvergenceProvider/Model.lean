import AxiomInferCompletionProvider
import AxiomInferConvergenceProvider.Joint

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.Probability
open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- The non-random configuration and momentum tape do not depend on the
Metropolis uniform. This is the progress premise of the verified completion
provider, now parameterized by the entire independent tape. -/
def CompletionTapeProgress {d : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : Nat → RMPositionAttempt d) : Prop :=
  (∀ᶠ p in atTop, providerMomentumRefreshBox (attempt p).config (attempt p).position (attempt p).draws = some none) ∨
    ∃ mom : Nat → BoxVec d,
      (∀ᶠ p in atTop, providerMomentumRefreshBox (attempt p).config (attempt p).position (attempt p).draws = some (some (mom p))) ∧
      PartialFinishProgress (fun p => rmPolicyEnergy (attempt p).config) (fun p => ((attempt p).position,mom p))
        (fun p => rmCompletionProbe (attempt p).config policy (attempt p).kickRadii (attempt p).driftRadii
          (attempt p).iterations n ((attempt p).position,mom p))

/-- A deterministic precision attempt for the fixed pair of random sources. -/
def providerJointAttempt {d k : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : RetryStream d k → Nat → RMPositionAttempt d) (u : ℝ → Nat → RatInterval)
    (z : RetryStream d k × ℝ) (p : Nat) : Option (BoxVec d) :=
  {(attempt z.1 p) with logUniform := u z.2 p}.runCompletion policy n

theorem provider_tape_progress_ae {d k : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : RetryStream d k → Nat → RMPositionAttempt d) (u : ℝ → Nat → RatInterval)
    (tape : RetryStream d k) (h : CompletionTapeProgress policy n (attempt tape))
    (hu : ∀ᵐ r ∂openUniform, TighteningScalar (u r) (Real.log r)) :
    ∀ᵐ r ∂openUniform, ∃ p out, providerJointAttempt policy n attempt u (tape,r) p = some out := by
  have he := provider_completion_search_ae policy n (attempt tape) u h hu
  filter_upwards [he] with r hr
  obtain ⟨budget,p,out,ho⟩ := hr
  have hs := (position_precision_search_selected _ _ _ _ ho).2
  exact ⟨p,out,hs⟩

/-- Lift the per-tape theorem to the actual independent capped-pair source.
The progress and measurability premises are still genuine obligations;
this result does not construct a raw-tape representation or prove that
the concrete interval oracles converge. -/
theorem provider_joint_completion_ae {d k : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : RetryStream d k → Nat → RMPositionAttempt d) (u : ℝ → Nat → RatInterval)
    (h : ∀ᵐ tape ∂retryStreamLaw d k, CompletionTapeProgress policy n (attempt tape))
    (hu : ∀ᵐ r ∂openUniform, TighteningScalar (u r) (Real.log r))
    (hm : ∀ p, MeasurableSet {z | providerJointAttempt policy n attempt u z p = none}) :
    ∀ᵐ z ∂(retryStreamLaw d k).prod openUniform, ∃ budget p out,
      positionPrecisionSearch (providerJointAttempt policy n attempt u z) (List.range (budget+1)) = some (p,out) := by
  let := open_uniform_probability
  apply joint_precision_finite_ae (retryStreamLaw d k) openUniform _ hm
  filter_upwards [h] with tape ht
  exact provider_tape_progress_ae policy n attempt u tape ht hu

/-- Under the same explicit premises, unresolved numerical mass decreases
to zero on the full joint random source. It is not counted as a hold. -/
theorem provider_joint_failure_mass_tendsto_zero {d k : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : RetryStream d k → Nat → RMPositionAttempt d) (u : ℝ → Nat → RatInterval)
    (h : ∀ᵐ tape ∂retryStreamLaw d k, CompletionTapeProgress policy n (attempt tape))
    (hu : ∀ᵐ r ∂openUniform, TighteningScalar (u r) (Real.log r))
    (hm : ∀ p, MeasurableSet {z | providerJointAttempt policy n attempt u z p = none}) :
    Tendsto (fun budget => ((retryStreamLaw d k).prod openUniform)
      (precisionFailureSet (providerJointAttempt policy n attempt u) budget)) atTop (𝓝 0) := by
  let := open_uniform_probability
  let : IsProbabilityMeasure (retryStreamLaw d k) := by unfold retryStreamLaw; infer_instance
  apply precision_failure_mass_tendsto_zero _ _ hm
  filter_upwards [provider_joint_completion_ae policy n attempt u h hu hm] with z hz
  obtain ⟨_,p,out,ho⟩ := hz
  exact ⟨p,out,(position_precision_search_selected _ _ _ _ ho).2⟩

end AxiomInfer.Provider

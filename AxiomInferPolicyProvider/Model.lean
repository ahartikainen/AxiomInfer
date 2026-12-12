import AxiomInferPolicyProvider.Policy
import AxiomInferRoundTripProvider

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Numerical radius search is only a way to find an enclosure of a
fixed branch. Policy checks do not depend on the selected radius. -/
def rmPolicyStepOracle {d : Nat} (c : RMRootConfig d) (eps : ℚ) (kr dr : List ℚ) (iterations : Nat)
    (a : Phase (BoxVec d)) : Option (BoxVec d × Phase (BoxVec d)) :=
  (rmAutomaticStep c eps kr dr iterations a).map (fun r => (r.half,r.output))

theorem rm_policy_step_oracle_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (eps : ℚ) (kr dr : List ℚ) (iterations : Nat) :
    LocalBoxStepOracle s.force s.velocity (eps : ℝ) (rmPolicyStepOracle c eps kr dr iterations) := by
  intro a z out ha ho
  cases hs : rmAutomaticStep c eps kr dr iterations a with
  | none => simp [rmPolicyStepOracle,hs] at ho
  | some r =>
    have he : (r.half,r.output) = out := by simpa [rmPolicyStepOracle,hs] using ho
    subst out
    obtain ⟨step,hh,_,_,hp⟩ := rm_automatic_step_sound s c hc hmetric eps kr dr iterations a r z ha hs
    exact ⟨step,hh,hp⟩

def rmPolicyEnergy {d : Nat} (c : RMRootConfig d) (a : Phase (BoxVec d)) : Option RatInterval :=
  (rmPhaseBox c.bits c.terms c.parts c.fuel c.alpha c.evaluate c.guess a.1 a.2).map RMPhaseBox.energy

theorem rm_policy_energy_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) :
    PartialEnergyOracle (RMHMC.energy model s.metricOps) (rmPolicyEnergy c) := by
  obtain ⟨ha,E,he⟩ := hc
  intro a z out hz ho
  unfold rmPolicyEnergy at ho
  rw [ha,he] at ho
  cases hp : rmPhaseBox c.bits c.terms c.parts c.fuel s.alpha E.eval c.guess a.1 a.2 with
  | none => simp [hp] at ho
  | some p =>
    have h := rm_phase_box_sound s E c.guess c.bits c.terms c.parts c.fuel a.1 a.2 z.1 z.2 hz.1 hz.2 p hp
    have heq : p.energy = out := by simpa [hp] using ho
    rw [← heq]
    exact h.2.2.2

def rmPolicyTransition {d : Nat} (c : RMRootConfig d) (eps : ℚ) (kr dr : List ℚ) (iterations n : Nat)
    (K D : BoxVec d) (O : Phase (BoxVec d) → Option Bool) (a : Phase (BoxVec d)) (u : RatInterval) :
    Option (Phase (BoxVec d)) :=
  policyBoxTransition (rmPolicyStepOracle c eps kr dr iterations) K D O (rmPolicyEnergy c) n a u

/-- Every successful numerical result refines the invariant guarded phase
reference using the same model, branch policy and original log draw.
This is partial correctness, not a proof of almost-sure completion. -/
theorem rm_policy_transition_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (eps : ℚ) (b : StableBranch s.force s.velocity (eps : ℝ)) (kr dr : List ℚ) (iterations n : Nat)
    (K D : BoxVec d) (hk : rootDomain K ⊆ b.kickRegion) (hd : rootDomain D ⊆ b.driftRegion)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (hz : phaseContains a z)
    (u : RatInterval) (r : ℝ) (hu : Contains u.real r)
    (ho : rmPolicyTransition c eps kr dr iterations n K D O a u = some out) :
    phaseContains out (guardedReference b n (RMHMC.energy model s.metricOps) z r) :=
  policy_box_transition_sound b _ (rm_policy_step_oracle_sound s c hc hmetric eps kr dr iterations)
    K D hk hd O hO (provider_force_even s) (provider_velocity_odd s) _ _ (rm_policy_energy_sound s c hc)
    n a out z hz u r hu ho

/-- The exact guarded phase kernel for the same model energy and fixed
branch used by the numerical transition. -/
noncomputable def rmPolicyKernel {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    {eps : ℝ} (b : StableBranch s.force s.velocity eps) (n : Nat)
    (hH : Measurable (RMHMC.energy model s.metricOps)) (mass : ℝ) :
    Kernel (Phase (Vec d)) (Phase (Vec d)) :=
  Continuous.involutiveMH (boltzmannWeight (RMHMC.energy model s.metricOps) mass)
    (boltzmann_measurable _ hH _) (guardedProposal (stableProposal b n) (stableRunDomain b n))
    (guarded_proposal_measurable _ _ (stable_proposal_measurable b n) (stable_run_domain_measurable b n))

theorem rm_policy_phase_invariant {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    {eps : ℝ} (b : StableBranch s.force s.velocity eps) (n : Nat)
    (hH : Measurable (RMHMC.energy model s.metricOps)) (mass : ℝ) :
    (rmPolicyKernel s b n hH mass).Invariant
      (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (RMHMC.energy model s.metricOps) mass)) :=
  stable_guarded_invariant b n _ hH mass

theorem rm_policy_uniform_law {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    {eps : ℝ} (b : StableBranch s.force s.velocity eps) (n : Nat)
    (hH : Measurable (RMHMC.energy model s.metricOps)) (mass : ℝ) (hm : 0 < mass) (z : Phase (Vec d)) :
    openUniform.map (fun u => guardedReference b n (RMHMC.energy model s.metricOps) z (Real.log u)) =
      rmPolicyKernel s b n hH mass z :=
  guarded_uniform_phase_law b n _ hH mass hm z

end AxiomInfer.Provider

import AxiomInferStableProvider.Certificate
import AxiomInferStableProvider.Smooth
import AxiomInferPolicyProvider

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

/-- The selected regions and the step size are stored together. Numerical
refinement may use different search radii but must not replace this policy. -/
structure RMUniformPolicy (d : Nat) where
  eps : ℚ
  admission : Phase (BoxVec d)
  kick : RootPlan d
  drift : RootPlan d

def initializeRMPolicy {d : Nat} (c : RMRootConfig d) (eps : ℚ) (iterations : Nat)
    (admission : Phase (BoxVec d)) (regions : List (BoxVec d × BoxVec d)) : Option (RMUniformPolicy d) :=
  (searchAutomaticUniformPlans c.bits eps c.force c.velocity (rmKickJacobian c eps) (rmDriftJacobian c eps)
    iterations admission regions).map (fun plans => ⟨eps,admission,plans.1,plans.2⟩)

def rmUniformPolicyTransition {d : Nat} (c : RMRootConfig d) (policy : RMUniformPolicy d)
    (kr dr : List ℚ) (iterations n : Nat) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  rmPolicyTransition c policy.eps kr dr iterations n policy.kick.domain policy.drift.domain
    (classifyPhaseDomain policy.admission) a u

/-- Numerical initialization produces a valid policy for the whole admitted
box, conditional only on the already certified provider and the model's
Hamiltonian derivative blocks. Root existence is no longer an input. -/
theorem initialize_rm_policy_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (blocks : ∀ q r, LocalHamiltonianBlocks s.force s.velocity q r)
    (eps : ℚ) (iterations : Nat) (admission : Phase (BoxVec d)) (regions : List (BoxVec d × BoxVec d))
    (policy : RMUniformPolicy d) (ho : initializeRMPolicy c eps iterations admission regions = some policy) :
    policy.eps = eps ∧ policy.admission = admission ∧
      ∃ b : StableBranch s.force s.velocity (policy.eps : ℝ), b.admitted = phaseDomain policy.admission ∧
        b.kickRegion = rootDomain policy.kick.domain ∧ b.driftRegion = rootDomain policy.drift.domain := by
  unfold initializeRMPolicy at ho
  cases hp : searchAutomaticUniformPlans c.bits eps c.force c.velocity (rmKickJacobian c eps)
      (rmDriftJacobian c eps) iterations admission regions with
  | none => simp [hp] at ho
  | some plans =>
    have he : (⟨eps,admission,plans.1,plans.2⟩ : RMUniformPolicy d) = policy := by simpa [hp] using ho
    subst policy
    obtain ⟨r,_,hr⟩ := search_automatic_uniform_plans_sound _ _ _ _ _ _ _ _ _ _ hp
    exact ⟨rfl,rfl,automatic_uniform_plans_sound c.bits eps s.force s.velocity blocks c.force c.velocity
      (rmKickJacobian c eps) (rmDriftJacobian c eps) (rm_config_force_sound s c hc) (rm_config_velocity_sound s c hc)
      (rm_kick_jacobian_valid s c hc eps) (rm_drift_jacobian_valid s c hc hmetric eps) iterations admission r.1 r.2 plans hr⟩

/-- The initialization selects a single exact branch before any random
transition. Every subsequently resolved transition, even with a different
valid arithmetic provider/budget, refines that *same* guarded reference. -/
theorem initialized_rm_policy_refines {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (blocks : ∀ q r, LocalHamiltonianBlocks s.force s.velocity q r)
    (eps : ℚ) (iterations : Nat) (admission : Phase (BoxVec d)) (regions : List (BoxVec d × BoxVec d))
    (policy : RMUniformPolicy d) (ho : initializeRMPolicy c eps iterations admission regions = some policy) :
    ∃ b : StableBranch s.force s.velocity (policy.eps : ℝ),
      b.admitted = phaseDomain policy.admission ∧
      (∀ (c' : RMRootConfig d), c'.Valid s → ∀ (kr dr : List ℚ) (m n : Nat)
        (a out : Phase (BoxVec d)) (z : Phase (Vec d)), phaseContains a z →
        ∀ (u : RatInterval) (r : ℝ), Contains u.real r →
        rmUniformPolicyTransition c' policy kr dr m n a u = some out →
        phaseContains out (guardedReference b n (RMHMC.energy model s.metricOps) z r)) ∧
      (∀ (n : Nat) (hH : Measurable (RMHMC.energy model s.metricOps)) (mass : ℝ),
        (rmPolicyKernel s b n hH mass).Invariant
          (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (RMHMC.energy model s.metricOps) mass))) := by
  obtain ⟨_,_,b,ha,hk,hd⟩ := initialize_rm_policy_sound s c hc hmetric blocks eps iterations admission regions policy ho
  refine ⟨b,ha,?_,fun n hH mass => rm_policy_phase_invariant s b n hH mass⟩
  intro c' hc' kr dr m n a out z hz u r hu h
  have hO : BranchDomainOracle b.admitted (classifyPhaseDomain policy.admission) := by
    rw [ha]
    exact classify_phase_domain_sound _
  exact rm_policy_transition_sound s c' hc' hmetric policy.eps b kr dr m n policy.kick.domain policy.drift.domain
    (by rw [hk]) (by rw [hd]) _ hO a out z hz u r hu h

/-- The model's existing coordinate-derivative theorems identify the
force with the position components of the Frechet derivative. -/
theorem provider_position_covector {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hH : ContDiff ℝ 2 (RMHMC.energy model s.metricOps)) (z : Phase (Vec d)) :
    s.force z.1 z.2 = positionCovector d (fderiv ℝ (RMHMC.energy model s.metricOps) z) := by
  funext i
  have he : (fun j : Fin d => if j = i then (1:ℝ) else 0) = Pi.single i (1:ℝ) := by
    funext j; by_cases hj : j = i <;> simp [hj]
  have hp := (coordinate_path_derivative z.1 i).prodMk (hasDerivAt_const (0:ℝ) z.2)
  rw [he] at hp
  have h := (hH.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp
    (by simp [coordinate_path_zero])
  exact (provider_energy_position_derivative s z.1 z.2 i).unique h

theorem provider_momentum_covector {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hH : ContDiff ℝ 2 (RMHMC.energy model s.metricOps)) (z : Phase (Vec d)) :
    s.velocity z.1 z.2 = momentumCovector d (fderiv ℝ (RMHMC.energy model s.metricOps) z) := by
  funext i
  have he : (fun j : Fin d => if j = i then (1:ℝ) else 0) = Pi.single i (1:ℝ) := by
    funext j; by_cases hj : j = i <;> simp [hj]
  have hp := (hasDerivAt_const (0:ℝ) z.1).prodMk (coordinate_path_derivative z.2 i)
  rw [he] at hp
  have h := (hH.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp
    (by simp [coordinate_path_zero])
  exact (provider_energy_momentum_derivative s z.1 z.2 i).unique h

/-- C2 regularity of the actual Hamiltonian replaces manually supplied
local blocks. Full metric differentiability remains a separate condition
for the verified automatic drift Jacobian. -/
noncomputable def smoothProviderBlocks {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hH : ContDiff ℝ 2 (RMHMC.energy model s.metricOps)) (q r : Vec d) :
    LocalHamiltonianBlocks s.force s.velocity q r :=
  smoothHamiltonianBlocks _ _ _ hH (provider_position_covector s hH) (provider_momentum_covector s hH) q r

theorem initialize_smooth_rm_policy_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (hH : ContDiff ℝ 2 (RMHMC.energy model s.metricOps))
    (eps : ℚ) (iterations : Nat) (admission : Phase (BoxVec d)) (regions : List (BoxVec d × BoxVec d))
    (policy : RMUniformPolicy d) (ho : initializeRMPolicy c eps iterations admission regions = some policy) :
    ∃ b : StableBranch s.force s.velocity (policy.eps : ℝ),
      b.admitted = phaseDomain policy.admission ∧
      (∀ (c' : RMRootConfig d), c'.Valid s → ∀ (kr dr : List ℚ) (m n : Nat)
        (a out : Phase (BoxVec d)) (z : Phase (Vec d)), phaseContains a z →
        ∀ (u : RatInterval) (r : ℝ), Contains u.real r →
        rmUniformPolicyTransition c' policy kr dr m n a u = some out →
        phaseContains out (guardedReference b n (RMHMC.energy model s.metricOps) z r)) ∧
      (∀ (n : Nat) (mass : ℝ),
        (rmPolicyKernel s b n hH.continuous.measurable mass).Invariant
          (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (RMHMC.energy model s.metricOps) mass))) := by
  obtain ⟨b,hb,hr,hi⟩ := initialized_rm_policy_refines s c hc hmetric (smoothProviderBlocks s hH)
    eps iterations admission regions policy ho
  exact ⟨b,hb,hr,fun n mass => hi n hH.continuous.measurable mass⟩

end AxiomInfer.Provider

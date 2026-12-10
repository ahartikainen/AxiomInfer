import AxiomInfer.MCMC.RMHMC.CoupledDensity
import AxiomInfer.MCMC.RMHMC.StableBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The guarded position kernel using the actual coupled polynomial energy
and normalized model-derived momentum density. The fixed branch still
carries the strict derivative and local-root contracts. -/
noncomputable def coupledGuardedKernel {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n : Nat) (c : ℝ) : Kernel (Vec d) (Vec d) :=
  conditionalPositionKernel (coupledMomentumKernel e alpha)
    (Continuous.involutiveMH
      (boltzmannWeight (fun z : Phase (Vec d) => coupledDenseEnergy e alpha z.1 z.2) (c*gaussianPhaseConstant d))
      (boltzmann_measurable _ (coupled_energy_measurable e alpha ha) _)
      (guardedProposal (stableProposal b n) (stableRunDomain b n))
      (guarded_proposal_measurable _ _ (stable_proposal_measurable b n) (stable_run_domain_measurable b n)))

/-- No measurable choice of eigenvectors, or externally supplied
momentum normalization, remains in the invariant position kernel. -/
theorem coupled_guarded_kernel_invariant {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n : Nat) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw (coupledModel e) c)] :
    (coupledGuardedKernel e alpha eps ha b n c).Invariant (targetLaw (coupledModel e) c) := by
  letI := coupled_momentum_kernel_markov e alpha ha
  unfold coupledGuardedKernel
  apply conditional_position_invariant
  rw [coupled_joint_law e alpha ha c hc]
  exact stable_guarded_invariant b n _ (coupled_energy_measurable e alpha ha) _

end AxiomInfer.RMHMC

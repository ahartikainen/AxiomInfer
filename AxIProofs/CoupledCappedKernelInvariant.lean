import AxiomInfer.MCMC.RMHMC.CoupledInvariant
import AxiomInfer.MCMC.RMHMC.GuardedRefresh
import AxIProofs.CoupledCappedLawDefinitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem coupled_capped_kernel_invariant {d : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n k : Nat) (c : ℝ) (hc : 0 ≤ c) [IsProbabilityMeasure (targetLaw (coupledModel e) c)] :
    (lazyKernel (coupledGuardedKernel e alpha eps ha b n c) (retrySuccess k ^ d)).Invariant
      (targetLaw (coupledModel e) c) := by
  exact lazy_kernel_invariant _ _ (coupled_guarded_kernel_invariant e alpha eps ha b n c hc)
    _ (retry_success_pow_le_one k d)

end AxiomInfer.RMHMC

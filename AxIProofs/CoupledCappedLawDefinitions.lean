import AxiomInfer.MCMC.RMHMC.CoupledInvariant
import AxiomInfer.MCMC.RMHMC.GuardedRefresh

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Canonical symmetric-factor momentum from a fixed capped pair tape.
The values are used only on the joint Gaussian-success event. -/
noncomputable def coupledPairMomentum {d k : Nat} (e : MultiPoly d) (alpha : ℝ)
    (q : Vec d) (r : RetryStream d k) : Vec d :=
  (coupledMomentumFactor e alpha q).mulVec (fun i => firstGaussianValue k (r i))

/-- Exact guarded reference on the same pair tape. Only actual exhausted
Gaussian trials give a holding transition without running the proposal. -/
noncomputable def coupledCappedPosition {d k : Nat} (e : MultiPoly d) (alpha eps : ℝ)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n : Nat) (q : Vec d) (r : RetryStream d k × ℝ) : Vec d := by
  classical
  exact if r.1 ∈ allGaussianSuccess d k then
    guardedUniformPosition b n (fun z => coupledDenseEnergy e alpha z.1 z.2) q
      (coupledPairMomentum e alpha q r.1,r.2) else q

theorem coupled_capped_exhausted_position {d k : Nat} (e : MultiPoly d) (alpha eps : ℝ)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n : Nat) (q : Vec d) (r : RetryStream d k × ℝ) (h : r.1 ∉ allGaussianSuccess d k) :
    coupledCappedPosition e alpha eps b n q r = q := by
  classical
  simp [coupledCappedPosition,h]

end AxiomInfer.RMHMC

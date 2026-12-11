import AxiomInfer.MCMC.RMHMC.CoupledInvariant
import AxiomInfer.MCMC.RMHMC.GuardedRefresh
import AxIProofs.CoupledCappedLawDefinitions
import AxIProofs.CoupledPairMomentumMeasurable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem coupled_capped_position_measurable {d k : Nat} (e : MultiPoly d) (alpha eps : ℝ) (ha : 0 < alpha)
    (b : StableBranch (coupledDenseForce e alpha) (coupledDenseVelocity e alpha) eps)
    (n : Nat) (q : Vec d) : Measurable (coupledCappedPosition (k := k) e alpha eps b n q) := by
  classical
  exact ((guarded_uniform_position_measurable b n _ (coupled_energy_measurable e alpha ha) q).comp
    (((coupled_pair_momentum_measurable (k := k) e alpha q).comp measurable_fst).prodMk measurable_snd)).ite
    ((all_gaussian_success_measurable d k).preimage measurable_fst) measurable_const

end AxiomInfer.RMHMC

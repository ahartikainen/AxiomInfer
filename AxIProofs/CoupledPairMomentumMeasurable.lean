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

theorem coupled_pair_momentum_measurable {d k : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) :
    Measurable (coupledPairMomentum (k := k) e alpha q) := by
  exact (coupled_momentum_linear_measurable e alpha q).comp
    (Measurable.of_eval fun i => (first_value_measurable k).comp (measurable_pi_apply i))

end AxiomInfer.RMHMC

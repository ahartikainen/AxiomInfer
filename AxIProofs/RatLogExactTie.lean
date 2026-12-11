import AxiomInfer.MCMC.RMHMC.AcceptanceResolution
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics

theorem rat_log_exact_tie (a b : ℚ) :
    ratLogDecision (RatInterval.point (min 0 (a-b))) (RatInterval.point a) (RatInterval.point b) = .accept := by
  simp [ratLogDecision,RatInterval.point]

end AxiomInfer.RMHMC

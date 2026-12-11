import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.MCMC.HMC.Leapfrog
import AxIProofs.Bank3HmcScalarKickError
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_hmc_scalar_drift_error (v vHat : ℝ → ℝ) (q qHat p pHat L η eq ep : ℝ)
    (hl : 0 ≤ L) (hq : |qHat-q| ≤ eq) (hp : |pHat-p| ≤ ep)
    (hLip : |v pHat-v p| ≤ L*|pHat-p|) (hV : |vHat pHat-v pHat| ≤ η) :
    |(AxiomInfer.HMC.drift vHat (qHat,pHat)).1-(AxiomInfer.HMC.drift v (q,p)).1| ≤ eq+η+L*ep := by
  exact bank3_hmc_scalar_kick_error v vHat p pHat q qHat L η ep eq hl hp hq hLip hV

end AxiomInfer.Bank3

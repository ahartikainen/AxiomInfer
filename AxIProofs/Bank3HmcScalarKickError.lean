import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.MCMC.HMC.Leapfrog
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_hmc_scalar_kick_error (g gHat : ℝ → ℝ) (q qHat p pHat L η eq ep : ℝ)
    (hl : 0 ≤ L) (hq : |qHat-q| ≤ eq) (hp : |pHat-p| ≤ ep)
    (hLip : |g qHat-g q| ≤ L*|qHat-q|) (hG : |gHat qHat-g qHat| ≤ η) :
    |(AxiomInfer.HMC.kick gHat (qHat,pHat)).2-(AxiomInfer.HMC.kick g (q,p)).2| ≤ ep+η+L*eq := by
  change |pHat+gHat qHat-(p+g q)| ≤ _
  rw [show pHat+gHat qHat-(p+g q) = (pHat-p)+(gHat qHat-g qHat)+(g qHat-g q) by ring]
  calc
    _ ≤ |(pHat-p)+(gHat qHat-g qHat)|+|g qHat-g q| := abs_add_le ..
    _ ≤ (|pHat-p|+|gHat qHat-g qHat|)+|g qHat-g q| := add_le_add_left (abs_add_le ..) _
    _ ≤ _ := add_le_add (add_le_add hp hG) (hLip.trans (mul_le_mul_of_nonneg_left hq hl))

end AxiomInfer.Bank3

import AxiomInfer.MCMC.HMC.Specification
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank2_mh_energy_error (old new oldHat newHat eo en : ℝ) (ho : |oldHat-old| ≤ eo) (hn : |newHat-new| ≤ en) :
    |(oldHat-newHat)-(old-new)| ≤ eo+en := by
  rw [show (oldHat-newHat)-(old-new)=(oldHat-old)-(newHat-new) by ring]
  exact (abs_sub _ _).trans (add_le_add ho hn)

end AxiomInfer.HMC

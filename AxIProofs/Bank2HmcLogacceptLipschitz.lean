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



theorem bank2_hmc_logaccept_lipschitz (o n o' n' : ℝ) : |logAcceptance o n-logAcceptance o' n'| ≤ |(o-n)-(o'-n')| := by
  unfold logAcceptance
  by_cases h1 : o-n ≤ 0 <;> by_cases h2 : o'-n' ≤ 0
  · rw [min_eq_right h1,min_eq_right h2]
  · rw [min_eq_right h1,min_eq_left (le_of_lt (lt_of_not_ge h2)),abs_of_nonpos (sub_nonpos.mpr h1),abs_of_nonpos (by linarith : o-n-(o'-n') ≤ 0)]
    linarith
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h1)),min_eq_right h2,abs_of_nonneg (by linarith : 0-(o'-n') ≥ 0),abs_of_nonneg (by linarith : o-n-(o'-n') ≥ 0)]
    linarith
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h1)),min_eq_left (le_of_lt (lt_of_not_ge h2)),sub_self,abs_zero]
    exact abs_nonneg _

end AxiomInfer.HMC

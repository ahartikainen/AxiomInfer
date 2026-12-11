import AxiomInfer.MCMC.HMC.Specification
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank_hmc_logaccept_zero_iff (old new : ℝ) : logAcceptance old new = 0 ↔ new ≤ old := by
  unfold logAcceptance
  constructor
  · intro h
    have h' := min_le_right 0 (old-new)
    rw [h] at h'
    linarith
  · intro h
    exact min_eq_left (sub_nonneg.mpr h)

end AxiomInfer.HMC

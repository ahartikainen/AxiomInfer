import AxiomInfer.MCMC.HMC.Specification
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank_hmc_logaccept_monotone (old new new' : ℝ) (h : new ≤ new') : logAcceptance old new' ≤ logAcceptance old new := by
  unfold logAcceptance
  exact min_le_min le_rfl (sub_le_sub_left h old)

end AxiomInfer.HMC

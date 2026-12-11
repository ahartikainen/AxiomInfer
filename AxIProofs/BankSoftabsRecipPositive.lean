import AxiomInfer.MCMC.RMHMC.SoftAbs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.RMHMC



theorem bank_softabs_recip_positive (alpha lambda : ℝ) (ha : 0 < alpha) : 0 < (softAbs alpha lambda)⁻¹ := by
  exact inv_pos.mpr (softAbs_positive ha _)

end AxiomInfer.RMHMC

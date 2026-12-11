import AxiomInfer.MCMC.RMHMC.SoftAbs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.RMHMC



theorem bank_softabs_zero_metric_energy {d : Nat} (alpha : ℝ) (p : Fin d → ℝ) : (∑ i, softAbs alpha 0 * p i^2) = (1/alpha) * ∑ i,p i^2 := by
  simp only [softAbs_zero,Finset.mul_sum]

end AxiomInfer.RMHMC

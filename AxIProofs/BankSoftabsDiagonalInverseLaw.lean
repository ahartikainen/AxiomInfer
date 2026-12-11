import AxiomInfer.MCMC.RMHMC.SoftAbs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.RMHMC



theorem bank_softabs_diagonal_inverse_law {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (l x : Fin d → ℝ) :
    (fun i => softAbs alpha (l i) * ((softAbs alpha (l i))⁻¹ * x i)) = x := by
  funext i
  field_simp [ne_of_gt (softAbs_positive ha (l i))]

end AxiomInfer.RMHMC

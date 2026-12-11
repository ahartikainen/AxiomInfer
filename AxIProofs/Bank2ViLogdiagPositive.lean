import Mathlib.Analysis.SpecialFunctions.Exp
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
namespace AxiomInfer.Variational



theorem bank2_vi_logdiag_positive {d : Nat} (logDiag : Fin d → ℝ) : 0 < ∏ i, Real.exp (logDiag i) := by
  exact Finset.prod_pos (fun i _ => Real.exp_pos _)

end AxiomInfer.Variational

import AxiomInfer.SMC.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_normalize_upper {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < total w) (i : I) : normalize w i ≤ 1 := by
  classical
  apply (div_le_iff₀ ht).mpr
  simpa [total] using (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i) : w i ≤ ∑ j,w j)

end AxiomInfer.SMC

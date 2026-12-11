import AxiomInfer.SMC.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_normalize_scale {I : Type*} [Fintype I] (w : I → ℝ) (c : ℝ) (hc : c ≠ 0) (ht : total w ≠ 0) (i : I) :
    normalize (fun j => c*w j) i = normalize w i := by
  unfold normalize
  have h : total (fun j => c*w j) = c*total w := by simp [total,Finset.mul_sum]
  rw [h]
  field_simp [hc,ht]

end AxiomInfer.SMC

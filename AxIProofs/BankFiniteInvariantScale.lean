import AxiomInfer.Probability.FiniteKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank_finite_invariant_scale {T : Type*} [Fintype T] (w : T → ℝ) (K : Kernel T) (c : ℝ) (h : Invariant w K) : Invariant (fun x => c*w x) K := by
  intro y
  simp only [mul_assoc, ← Finset.mul_sum, h y]

end AxiomInfer.Finite

import AxiomInfer.Probability.FiniteKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank_finite_compose_assoc {T : Type*} [Fintype T] (K L M : Kernel T) (x y : T) :
    (compose (compose K L) M).mass x y = (compose K (compose L M)).mass x y := by
  change (∑ z, (∑ j, K.mass x j * L.mass j z) * M.mass z y) = (∑ j, K.mass x j * (∑ z, L.mass j z * M.mass z y))
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end AxiomInfer.Finite

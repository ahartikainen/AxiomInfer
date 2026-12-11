import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Probability.FiniteKernel
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_validation_uniform_kernel_invariance {n : Nat} (K : AxiomInfer.Finite.Kernel (Fin n)) (hc : ∀ y, ∑ x, K.mass x y = 1) :
    AxiomInfer.Finite.Invariant (fun _ => (1 : ℝ)/(n : ℝ)) K := by
  intro y
  rw [← Finset.mul_sum,hc y,mul_one]

end AxiomInfer.Bank3

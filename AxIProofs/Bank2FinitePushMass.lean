import AxiomInfer.Probability.FiniteKernel
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank2_finite_push_mass {X : Type*} [Fintype X] (K : Kernel X) (v : X → ℝ) :
    (∑ y, ∑ x, v x*K.mass x y) = ∑ x, v x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, K.row_sum, mul_one]

end AxiomInfer.Finite

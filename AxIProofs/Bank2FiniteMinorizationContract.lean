import AxiomInfer.Probability.FiniteKernel
import AxIProofs.Bank2FinitePushL1
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank2_finite_minorization_contract {X : Type*} [Fintype X] (K R : Kernel X) (a : ℝ) (nu v : X → ℝ)
    (ha1 : a ≤ 1) (hz : ∑ x, v x = 0)
    (hm : ∀ x y, K.mass x y = a*nu y+(1-a)*R.mass x y) :
    (∑ y, |∑ x, v x*K.mass x y|) ≤ (1-a)*(∑ x, |v x|) := by
  have h : ∀ y, (∑ x, v x*K.mass x y) = (1-a)*(∑ x, v x*R.mass x y) := by
    intro y
    calc
      (∑ x, v x*K.mass x y) = ∑ x, (v x*(a*nu y)+(1-a)*(v x*R.mass x y)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hm]
        ring
      _ = (1-a)*(∑ x, v x*R.mass x y) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hz]
        ring
  have he : (∑ y, |∑ x, v x*K.mass x y|) = (1-a)*(∑ y, |∑ x, v x*R.mass x y|) := by
    simp_rw [h, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1)]
    rw [Finset.mul_sum]
  rw [he]
  exact mul_le_mul_of_nonneg_left (bank2_finite_push_l1 R v) (sub_nonneg.mpr ha1)

end AxiomInfer.Finite

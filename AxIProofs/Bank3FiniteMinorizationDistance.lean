import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Probability.FiniteKernel
import AxIProofs.Bank2FiniteMinorizationContract
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_finite_minorization_distance {X : Type*} [Fintype X] (K R : AxiomInfer.Finite.Kernel X) (a : ℝ) (nu p q : X → ℝ)
    (ha : a ≤ 1) (hm : ∑ x, p x = ∑ x, q x)
    (hk : ∀ x y, K.mass x y = a*nu y+(1-a)*R.mass x y) :
    (∑ y, |(∑ x, p x*K.mass x y)-(∑ x, q x*K.mass x y)|) ≤ (1-a)*(∑ x, |p x-q x|) := by
  have hz : (∑ x, (p x-q x)) = 0 := by rw [Finset.sum_sub_distrib, hm, sub_self]
  calc
    _ = ∑ y, |∑ x, (p x-q x)*K.mass x y| := by
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := AxiomInfer.Finite.bank2_finite_minorization_contract K R a nu (fun x => p x-q x) ha hz hk

end AxiomInfer.Bank3

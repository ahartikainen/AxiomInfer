import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Probability.FiniteKernel
import AxIProofs.Bank3FiniteRowPerturbation
import AxIProofs.Bank3FiniteMinorizationDistance
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_finite_perturbed_step {X : Type*} [Fintype X] (K L R : AxiomInfer.Finite.Kernel X) (a ε : ℝ) (nu p q : X → ℝ)
    (ha : a ≤ 1) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hk : ∀ x y, K.mass x y = a*nu y+(1-a)*R.mass x y)
    (he : ∀ x, (∑ y, |L.mass x y-K.mass x y|) ≤ ε) :
    (∑ y, |(∑ x, p x*L.mass x y)-(∑ x, q x*K.mass x y)|) ≤ ε+(1-a)*(∑ x, |p x-q x|) := by
  have h1 := bank3_finite_row_perturbation L K p ε hp hm he
  have h2 := bank3_finite_minorization_distance K R a nu p q ha (hm.trans hq.symm) hk
  calc
    _ ≤ ∑ y, (|(∑ x, p x*L.mass x y)-(∑ x, p x*K.mass x y)| + |(∑ x, p x*K.mass x y)-(∑ x, q x*K.mass x y)|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [show (∑ x, p x*L.mass x y)-(∑ x, q x*K.mass x y) = ((∑ x, p x*L.mass x y)-(∑ x, p x*K.mass x y))+((∑ x, p x*K.mass x y)-(∑ x, q x*K.mass x y)) by ring]
      exact abs_add_le ..
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

end AxiomInfer.Bank3

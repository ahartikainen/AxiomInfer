import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Probability.FiniteKernel
import AxIProofs.Bank3FinitePerturbedStep
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_finite_stationary_perturbation {X : Type*} [Fintype X] (K L R : AxiomInfer.Finite.Kernel X) (a ε : ℝ) (nu p q : X → ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hk : ∀ x y, K.mass x y = a*nu y+(1-a)*R.mass x y)
    (he : ∀ x, (∑ y, |L.mass x y-K.mass x y|) ≤ ε)
    (hL : AxiomInfer.Finite.Invariant p L) (hK : AxiomInfer.Finite.Invariant q K) :
    (∑ x, |p x-q x|) ≤ ε/a := by
  have h := bank3_finite_perturbed_step K L R a ε nu p q ha1 hp hm hq hk he
  have hL' := fun y => hL y
  have hK' := fun y => hK y
  change (∀ y, (∑ x, p x*L.mass x y) = p y) at hL'
  change (∀ y, (∑ x, q x*K.mass x y) = q y) at hK'
  simp_rw [hL', hK'] at h
  apply (le_div_iff₀ ha).2
  nlinarith

end AxiomInfer.Bank3

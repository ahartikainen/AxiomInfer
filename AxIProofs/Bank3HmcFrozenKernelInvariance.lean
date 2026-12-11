import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Probability.FiniteKernel
import AxIProofs.Bank2FiniteMinorizationIterate
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_hmc_frozen_kernel_invariance {X : Type*} [Fintype X] (w : X → ℝ) (K : AxiomInfer.Finite.Kernel X)
    (h : AxiomInfer.Finite.Invariant w K) (n : Nat) :
    (∑ y, AxiomInfer.Finite.bank2PushIter K w n y) = ∑ y, w y ∧ AxiomInfer.Finite.bank2PushIter K w n = w := by
  have hf : AxiomInfer.Finite.bank2PushIter K w n = w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext y
      change (∑ x, AxiomInfer.Finite.bank2PushIter K w n x * K.mass x y) = w y
      rw [ih]
      exact h y
  exact ⟨by rw [hf],hf⟩

end AxiomInfer.Bank3

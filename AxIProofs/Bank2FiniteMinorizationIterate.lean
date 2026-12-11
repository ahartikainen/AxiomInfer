import AxiomInfer.Probability.FiniteKernel
import AxIProofs.Bank2FiniteMinorizationContract
import AxIProofs.Bank2FinitePushMass
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Finite

noncomputable def bank2PushIter {X : Type*} [Fintype X] (K : Kernel X) (v : X → ℝ) : Nat → X → ℝ
  | 0 => v
  | n+1 => fun y => ∑ x, bank2PushIter K v n x * K.mass x y

theorem bank2_finite_minorization_iterate {X : Type*} [Fintype X] (K R : Kernel X) (a : ℝ) (nu v : X → ℝ)
    (ha1 : a ≤ 1) (hz : ∑ x, v x = 0)
    (hm : ∀ x y, K.mass x y = a*nu y+(1-a)*R.mass x y) (n : Nat) :
    (∑ y, |bank2PushIter K v n y|) ≤ (1-a)^n*(∑ x, |v x|) := by
  have hmass : ∀ k, (∑ x, bank2PushIter K v k x) = 0 := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih => simpa only [bank2PushIter, bank2_finite_push_mass] using ih
  induction n with
  | zero => simp [bank2PushIter]
  | succ n ih =>
    calc
      (∑ y, |bank2PushIter K v (n+1) y|) ≤ (1-a)*(∑ x, |bank2PushIter K v n x|) :=
        bank2_finite_minorization_contract K R a nu (bank2PushIter K v n) ha1 (hmass n) hm
      _ ≤ (1-a)*((1-a)^n*(∑ x, |v x|)) := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha1)
      _ = (1-a)^(n+1)*(∑ x, |v x|) := by rw [pow_succ]; ring

end AxiomInfer.Finite

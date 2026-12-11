import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxIProofs.Bank3SmcEvidenceProductError
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_smc_multistage_evidence_error (z zHat g gHat ez eg : Nat → ℝ) (h0 : |zHat 0-z 0| ≤ ez 0)
    (hZ : ∀ n, z (n+1) = z n*g n) (hHat : ∀ n, zHat (n+1) = zHat n*gHat n)
    (hG : ∀ n, |gHat n-g n| ≤ eg n) (hE : ∀ n, |zHat n| *eg n+|g n| *ez n ≤ ez (n+1)) (n : Nat) :
    |zHat n-z n| ≤ ez n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [hZ n,hHat n]
    exact (bank3_smc_evidence_product_error _ _ _ _ _ _ ih (hG n)).trans (hE n)

end AxiomInfer.Bank3

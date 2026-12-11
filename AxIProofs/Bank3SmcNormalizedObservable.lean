import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.SMC.Weights
import AxIProofs.Bank3FiniteObservableError
import AxIProofs.Bank3SmcNormalizedL1
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_smc_normalized_observable {n : Nat} (w v f e : Fin n → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < AxiomInfer.SMC.total w) (hV : 0 < AxiomInfer.SMC.total v)
    (he : ∀ i, |v i-w i| ≤ e i) (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) :
    |AxiomInfer.SMC.expectation (AxiomInfer.SMC.normalize v) f-AxiomInfer.SMC.expectation (AxiomInfer.SMC.normalize w) f| ≤ C*(2*(∑ i, e i)/AxiomInfer.SMC.total v) := by
  exact (bank3_finite_observable_error (AxiomInfer.SMC.normalize v) (AxiomInfer.SMC.normalize w) f C hf).trans
    (mul_le_mul_of_nonneg_left (bank3_smc_normalized_l1 w v e hw hW hV he) hC)

end AxiomInfer.Bank3

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.SMC.Weights
import AxIProofs.AadErrorFiniteSum
import AxIProofs.Bank2SmcResamplingProbabilityError
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_smc_normalized_l1 {n : Nat} (w v : Fin n → ℝ) (e : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < AxiomInfer.SMC.total w) (hV : 0 < AxiomInfer.SMC.total v)
    (he : ∀ i, |v i-w i| ≤ e i) :
    (∑ i, |AxiomInfer.SMC.normalize v i-AxiomInfer.SMC.normalize w i|) ≤
    2*(∑ i, e i)/AxiomInfer.SMC.total v := by
  have ht : |AxiomInfer.SMC.total v-AxiomInfer.SMC.total w| ≤ ∑ i, e i :=
    AxiomADBatch.L4Wave1.error_finite_sum v w e he
  have hs := fun i => AxiomInfer.SMC.bank2_smc_resampling_probability_error (w i) (v i) (AxiomInfer.SMC.total w) (AxiomInfer.SMC.total v) (e i) (∑ j, e j) hW hV (he i) ht
  calc
    _ ≤ ∑ i, (AxiomInfer.SMC.total w*e i+w i*(∑ j, e j))/(AxiomInfer.SMC.total v*AxiomInfer.SMC.total w) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [AxiomInfer.SMC.normalize, abs_of_nonneg (hw i)] using hs i
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change (AxiomInfer.SMC.total w*(∑ i, e i)+AxiomInfer.SMC.total w*(∑ i, e i))/(AxiomInfer.SMC.total v*AxiomInfer.SMC.total w) = _
      field_simp [ne_of_gt hW,ne_of_gt hV]; ring

end AxiomInfer.Bank3

import AxiomInfer.Core.Model
import AxIProofs.AadErrorFiniteSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer



theorem bank2_provider_hvp_directional_error {d : Nat} (gradient : Vec d → Vec d) (q v hv approx direction error : Vec d)
    (h : HessianVectorAt gradient q v hv) (he : ∀ i, |approx i-hv i| ≤ error i) :
    |(∑ i, approx i*direction i)-(∑ i, ((fderiv ℝ gradient q) v) i*direction i)| ≤ ∑ i, error i*|direction i| := by
  rw [h.2]
  apply AxiomADBatch.L4Wave1.error_finite_sum
  intro i
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)

end AxiomInfer

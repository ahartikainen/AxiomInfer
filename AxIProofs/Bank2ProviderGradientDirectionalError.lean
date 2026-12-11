import AxiomInfer.Core.Model
import AxIProofs.AadErrorFiniteSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer



theorem bank2_provider_gradient_directional_error {d : Nat} (model : Model d) (q g approx v error : Vec d)
    (hg : GradientAt model q g) (he : ∀ i, |approx i-g i| ≤ error i) :
    |(∑ i, approx i*v i)-(fderiv ℝ model.logDensity q) v| ≤ ∑ i, error i*|v i| := by
  rw [hg.2 v]
  apply AxiomADBatch.L4Wave1.error_finite_sum
  intro i
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)

end AxiomInfer

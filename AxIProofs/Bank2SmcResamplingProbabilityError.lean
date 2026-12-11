import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank2_smc_resampling_probability_error (a aHat z zHat ea ez : ℝ) (hz : 0 < z) (hh : 0 < zHat)
    (ha : |aHat-a| ≤ ea) (he : |zHat-z| ≤ ez) :
    |aHat/zHat-a/z| ≤ (z*ea+|a| * ez)/(zHat*z) := by
  have hden : 0 < zHat*z := mul_pos hh hz
  have heq : aHat/zHat-a/z = ((aHat-a)*z-a*(zHat-z))/(zHat*z) := by field_simp [hz.ne',hh.ne']; ring
  rw [heq,abs_div,abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ hden.le
  calc
    |(aHat-a)*z-a*(zHat-z)| ≤ |(aHat-a)*z| + |a*(zHat-z)| := abs_sub _ _
    _ ≤ z*ea+|a| * ez := by
      rw [abs_mul,abs_mul,abs_of_pos hz]
      exact add_le_add (by simpa [mul_comm] using mul_le_mul_of_nonneg_right ha hz.le) (mul_le_mul_of_nonneg_left he (abs_nonneg _))

end AxiomInfer.SMC

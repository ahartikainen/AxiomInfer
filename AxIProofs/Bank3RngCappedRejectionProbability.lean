import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_rng_capped_rejection_probability (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : Nat) : 0 ≤ r^n ∧ r^(n+1) ≤ r^n := by
  exact ⟨pow_nonneg h0 _,by rw [pow_succ]; simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 n)⟩

end AxiomInfer.Bank3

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



theorem bank3_rmhmc_contraction_residual (f : ℝ → ℝ) (x root ρ ε : ℝ) (hr1 : ρ < 1)
    (hroot : f root = root) (hLip : |f x-f root| ≤ ρ*|x-root|) (hres : |x-f x| ≤ ε) : |x-root| ≤ ε/(1-ρ) := by
  have h := abs_add_le (x-f x) (f x-root)
  rw [show x-f x+(f x-root) = x-root by ring] at h
  have hLip' : |f x-root| ≤ ρ*|x-root| := by simpa only [hroot] using hLip
  have ht := h.trans (add_le_add hres hLip')
  apply (le_div_iff₀ (by linarith : 0 < 1-ρ)).2
  nlinarith

end AxiomInfer.Bank3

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
namespace AxiomInfer.RMHMC



theorem bank2_rmhmc_metric_ridge_spd {d : Nat} (x : Fin d → ℝ) (ridge : ℝ) (quad : ℝ) (hq : 0 ≤ quad) (hr : 0 < ridge)
    (hne : ∃ i, x i ≠ 0) : 0 < quad+ridge*(∑ i, (x i)^2) := by
  obtain ⟨i,hi⟩ := hne
  have hs : 0 < ∑ j, (x j)^2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  exact add_pos_of_nonneg_of_pos hq (mul_pos hr hs)

end AxiomInfer.RMHMC

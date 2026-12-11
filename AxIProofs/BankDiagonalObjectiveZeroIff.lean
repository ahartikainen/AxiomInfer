import AxiomInfer.Optimization.DiagonalConvergence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank_diagonal_objective_zero_iff {d : Nat} (a center x : QPoint d) (ha : ∀ i, 0 < a i) : diagonalObjective a center x = 0 ↔ x = center := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hp : 0 < a i * (x i - center i)^2 := mul_pos (ha i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
    have hs : a i * (x i-center i)^2 ≤ ∑ j, a j*(x j-center j)^2 := Finset.single_le_sum (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (Finset.mem_univ i)
    unfold diagonalObjective at h
    linarith
  · intro h
    simp [diagonalObjective,h]

end AxiomInfer.Optimization

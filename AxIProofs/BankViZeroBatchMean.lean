import AxiomInfer.Variational.NumericalAffine
import AxIProofs.PositiveDivisionUnresolvedIff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank_vi_zero_batch_mean (p n : Nat) (xs : Fin n → AxiomInfer.Numerics.RatInterval) : boxMean p n xs = none ↔ n = 0 := by
  by_cases h : n = 0
  · simp [boxMean,h]
  · have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    simp [boxMean,h,AxiomInfer.Numerics.positive_division_unresolved_iff,AxiomInfer.Numerics.RatInterval.point,not_le.mpr hn]

end AxiomInfer.Variational

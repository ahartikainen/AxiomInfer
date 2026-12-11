import AxiomInfer.MCMC.RMHMC.SoftAbs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.RMHMC



theorem bank_softabs_diagonal_zero_iff {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (l x : Fin d → ℝ) :
    (∑ i, softAbs alpha (l i) * (x i)^2) = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    by_contra hn
    have hp := softAbs_diagonal_positive ha l x i hn
    rw [h] at hp
    exact (lt_irrefl 0) hp
  · intro h
    simp [h]

end AxiomInfer.RMHMC

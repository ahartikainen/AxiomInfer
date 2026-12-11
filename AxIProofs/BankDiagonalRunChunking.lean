import AxiomInfer.Optimization.DiagonalConvergence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank_diagonal_run_chunking {d : Nat} (rate : ℚ) (a center x : QPoint d) (n m : Nat) :
    diagonalRun rate a center (n+m) x = diagonalRun rate a center m (diagonalRun rate a center n x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change diagonalStep rate a center (diagonalRun rate a center (n+m) x) = diagonalStep rate a center (diagonalRun rate a center m (diagonalRun rate a center n x))
    rw [ih]

end AxiomInfer.Optimization

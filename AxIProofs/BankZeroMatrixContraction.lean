import AxiomInfer.Numerics.VectorInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_zero_matrix_contraction {m : Nat} (p : Nat) (a : Fin m → Fin 0 → RatInterval) (b : Fin 0 → RatInterval) :
    matrixVector p a b = fun _ => RatInterval.point 0 := by
  rfl

end AxiomInfer.Numerics

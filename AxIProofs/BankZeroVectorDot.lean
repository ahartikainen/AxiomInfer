import AxiomInfer.Numerics.VectorInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_zero_vector_dot (p : Nat) (a b : Fin 0 → RatInterval) : vectorDot p a b = RatInterval.point 0 := by
  rfl

end AxiomInfer.Numerics

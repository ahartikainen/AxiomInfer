import AxiomInfer.Numerics.VectorInterval
import AxIProofs.BankIntervalWidthError
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_interval_mixed_precision_dot {n : Nat} (p q : Nat) (a b : Fin n → RatInterval) (x y : Fin n → ℝ)
    (hx : ∀ i, Contains (a i).real (x i)) (hy : ∀ i, Contains (b i).real (y i))
    (u : ℝ) (hu : Contains (vectorDot p a b).real u) :
    |u - (∑ i, x i * y i)| ≤ ((vectorDot p a b).hi : ℝ) - ((vectorDot p a b).lo : ℝ) ∧
    Contains (vectorDot q a b).real (∑ i, x i * y i) := by
  exact ⟨bank_interval_width_error _ _ _ hu (vector_dot_sound p a b x y hx hy), vector_dot_sound q a b x y hx hy⟩

end AxiomInfer.Numerics

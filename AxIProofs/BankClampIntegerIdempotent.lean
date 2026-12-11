import AxiomInfer.Numerics.GlobalBinaryRound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_clamp_integer_idempotent (lo hi k : Int) (h : lo ≤ hi) : clampInteger lo hi (clampInteger lo hi k) = clampInteger lo hi k := by
  obtain ⟨hl, hh⟩ := clamp_integer_bounds lo hi k h
  unfold clampInteger at *
  rw [min_eq_right hh, max_eq_right hl]

end AxiomInfer.Numerics

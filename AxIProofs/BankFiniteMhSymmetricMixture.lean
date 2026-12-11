import AxiomInfer.Probability.FiniteKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank_finite_mh_symmetric_mixture {T : Type*} [Fintype T] (w : T → ℝ) (K L : Kernel T) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hk : DetailedBalance w K) (hl : DetailedBalance w L) : DetailedBalance w (mixture K L a ha hb) := by
  intro x y
  change w x * (a*K.mass x y + (1-a)*L.mass x y) = w y * (a*K.mass y x + (1-a)*L.mass y x)
  calc
    _ = a*(w x*K.mass x y) + (1-a)*(w x*L.mass x y) := by ring
    _ = a*(w y*K.mass y x) + (1-a)*(w y*L.mass y x) := by rw [hk x y,hl x y]
    _ = _ := by ring

end AxiomInfer.Finite

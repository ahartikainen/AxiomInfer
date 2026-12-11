import AxiomInfer.Probability.FiniteKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Finite



theorem bank_finite_mass_upper {T : Type*} [Fintype T] (K : Kernel T) (x y : T) : K.mass x y ≤ 1 := by
  classical
  calc
    K.mass x y ≤ ∑ j, K.mass x j := Finset.single_le_sum (fun j _ => K.nonneg x j) (Finset.mem_univ y)
    _ = 1 := K.row_sum x

end AxiomInfer.Finite

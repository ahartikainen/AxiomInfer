import AxiomInfer.Core.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer



theorem bank_oracle_gradient_unique {d : Nat} (model : Model d) (q g h : Vec d) (hg : GradientAt model q g) (hh : GradientAt model q h) : g = h := by
  classical
  funext i
  let v : Vec d := fun j => if j = i then 1 else 0
  have he := (hg.2 v).symm.trans (hh.2 v)
  simpa [v, mul_ite, Finset.sum_ite_eq'] using he

end AxiomInfer

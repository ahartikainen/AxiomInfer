import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.Core.Model
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_ad_gradient_unique {d : Nat} (model : AxiomInfer.Model d) (q g h : AxiomInfer.Vec d)
    (hg : AxiomInfer.GradientAt model q g) (hh : AxiomInfer.GradientAt model q h) : g = h := by
  classical
  funext i
  let v : AxiomInfer.Vec d := fun j => if j=i then 1 else 0
  have he := (hg.2 v).symm.trans (hh.2 v)
  simpa [v,Finset.sum_ite_eq'] using he

end AxiomInfer.Bank3

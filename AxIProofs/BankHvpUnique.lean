import AxiomInfer.Core.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer



theorem bank_hvp_unique {d : Nat} (g : Vec d → Vec d) (q v a b : Vec d) (ha : HessianVectorAt g q v a) (hb : HessianVectorAt g q v b) : a = b := by
  exact ha.2.symm.trans hb.2

end AxiomInfer

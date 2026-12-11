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



theorem bank3_ad_hvp_linear {d : Nat} (g : AxiomInfer.Vec d → AxiomInfer.Vec d) (q v w hv hw : AxiomInfer.Vec d) (a b : ℝ)
    (h1 : AxiomInfer.HessianVectorAt g q v hv) (h2 : AxiomInfer.HessianVectorAt g q w hw) :
    AxiomInfer.HessianVectorAt g q (a • v+b • w) (a • hv+b • hw) := by
  refine ⟨h1.1, ?_⟩
  rw [map_add,map_smul,map_smul,h1.2,h2.2]

end AxiomInfer.Bank3

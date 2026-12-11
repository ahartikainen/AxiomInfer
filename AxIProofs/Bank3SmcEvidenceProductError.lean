import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxIProofs.AadErrorMul
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_smc_evidence_product_error (z zHat g gHat ez eg : ℝ) (hz : |zHat-z| ≤ ez) (hg : |gHat-g| ≤ eg) :
    |zHat*gHat-z*g| ≤ |zHat| *eg+|g| *ez := by
  exact AxiomADBatch.L4Wave1.error_mul zHat gHat z g ez eg hz hg

end AxiomInfer.Bank3

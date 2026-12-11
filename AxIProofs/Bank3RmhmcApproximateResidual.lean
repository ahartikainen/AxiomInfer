import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxIProofs.Bank3RmhmcContractionResidual
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_rmhmc_approximate_residual (f fHat : ℝ → ℝ) (x root ρ ε η : ℝ) (hr1 : ρ < 1)
    (hroot : f root = root) (hLip : |f x-f root| ≤ ρ*|x-root|)
    (hres : |x-fHat x| ≤ ε) (herr : |fHat x-f x| ≤ η) : |x-root| ≤ (ε+η)/(1-ρ) := by
  apply bank3_rmhmc_contraction_residual f x root ρ (ε+η) hr1 hroot hLip
  rw [show x-f x = (x-fHat x)+(fHat x-f x) by ring]
  exact (abs_add_le ..).trans (add_le_add hres herr)

end AxiomInfer.Bank3

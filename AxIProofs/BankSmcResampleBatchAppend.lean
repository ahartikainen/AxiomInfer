import AxiomInfer.SMC.NumericalResampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_resample_batch_append (capacity : Nat) (ws as bs : List Nat) : resampleBatch capacity ws (as++bs) = resampleBatch capacity ws as ++ resampleBatch capacity ws bs := by
  simp [resampleBatch]

end AxiomInfer.SMC

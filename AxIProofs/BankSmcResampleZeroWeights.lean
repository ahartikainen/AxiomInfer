import AxiomInfer.SMC.NumericalResampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_resample_zero_weights (capacity word : Nat) (ws : List Nat) (h : ws.sum = 0) : resampleWord capacity ws word = none := by
  simp [resampleWord,h,AxiomInfer.Execution.boundedRank]

end AxiomInfer.SMC

import AxiomInfer.SMC.NumericalResampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_resample_failed_word (capacity word : Nat) (ws : List Nat) (h : AxiomInfer.Execution.boundedRank capacity ws.sum word = none) : resampleWord capacity ws word = none := by
  simp [resampleWord,h]

end AxiomInfer.SMC

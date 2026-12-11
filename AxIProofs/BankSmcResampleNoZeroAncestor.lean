import AxiomInfer.SMC.NumericalResampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_resample_no_zero_ancestor (capacity : Nat) (ws words : List Nat) (i : Nat) (h : AxiomInfer.Probability.weightAt ws i = 0) : some i ∉ resampleBatch capacity ws words := by
  intro hm
  have hp := (resample_batch_sound capacity ws words i hm).2
  rw [h] at hp
  exact (Nat.lt_irrefl 0) hp

end AxiomInfer.SMC

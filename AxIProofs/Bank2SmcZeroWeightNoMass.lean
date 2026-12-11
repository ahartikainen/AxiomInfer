import AxiomInfer.SMC.Weights
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank2_smc_zero_weight_no_mass {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : total w = 0) : ∀ i, w i = 0 := by
  intro i
  have h : w i ≤ total w := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
  exact le_antisymm (ht ▸ h) (hw i)

end AxiomInfer.SMC

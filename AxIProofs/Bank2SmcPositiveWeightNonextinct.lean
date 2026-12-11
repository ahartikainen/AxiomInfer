import AxiomInfer.SMC.Weights
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank2_smc_positive_weight_nonextinct {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hi : ∃ i, 0 < w i) : 0 < total w := by
  obtain ⟨i,h⟩ := hi
  exact h.trans_le (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i))

end AxiomInfer.SMC

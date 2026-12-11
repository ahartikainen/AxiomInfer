import AxiomInfer.SMC.AdaptiveDecision
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank2_smc_ess_scale_invariant {n : Nat} (w : Fin n → ℝ) (c : ℝ) (t : ℚ) (hc : 0 < c) :
    essBelow t (fun i => c*w i) ↔ essBelow t w := by
  unfold essBelow
  have hsum : (∑ i, c*w i) = c*(∑ i,w i) := (Finset.mul_sum _ _ _).symm
  have hsq : (∑ i, (c*w i)*(c*w i)) = c^2*(∑ i,w i*w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum,hsq]
  have hl : (c*(∑ i,w i))*(c*(∑ i,w i)) = c^2*((∑ i,w i)*(∑ i,w i)) := by ring
  have hr : (t:ℝ)*(c^2*(∑ i,w i*w i)) = c^2*((t:ℝ)*(∑ i,w i*w i)) := by ring
  rw [hl,hr]
  exact mul_lt_mul_iff_right₀ (by positivity : 0 < c^2)

end AxiomInfer.SMC

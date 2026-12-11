import AxiomInfer.MCMC.NUTS.Weights
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank2_nuts_weight_zero_branch (w other : ℝ) (hw : 0 ≤ w) (ho : 0 < other) : w/(w+other) = 0 ↔ w = 0 := by
  have hd : w+other ≠ 0 := by positivity
  constructor
  · intro h
    exact (div_eq_zero_iff.mp h).resolve_right hd
  · rintro rfl
    simp

end AxiomInfer.NUTS

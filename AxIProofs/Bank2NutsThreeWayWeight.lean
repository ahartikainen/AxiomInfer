import AxiomInfer.MCMC.NUTS.Weights
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank2_nuts_three_way_weight (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a+b)/(a+b+c))*(b/(a+b)) = b/(a+b+c) := by
  have h : a+b ≠ 0 := by positivity
  have h' : a+b+c ≠ 0 := by positivity
  field_simp [h,h']

end AxiomInfer.NUTS

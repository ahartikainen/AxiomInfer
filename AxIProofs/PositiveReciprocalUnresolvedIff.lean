import AxiomInfer.Numerics.RationalInterval
set_option autoImplicit false
namespace AxiomInfer.Numerics

theorem positive_reciprocal_unresolved_iff (a : RatInterval) : a.recipPositive = none ↔ a.lo ≤ 0 := by
  unfold RatInterval.recipPositive
  split <;> simp_all [not_lt]

end AxiomInfer.Numerics

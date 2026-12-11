import AxiomInfer.Numerics.RationalInterval
import AxIProofs.PositiveReciprocalUnresolvedIff
set_option autoImplicit false
namespace AxiomInfer.Numerics

theorem positive_division_unresolved_iff (a b : RatInterval) : a.divPositive b = none ↔ b.lo ≤ 0 := by
  unfold RatInterval.divPositive
  rw [Option.map_eq_none_iff]
  exact positive_reciprocal_unresolved_iff b

end AxiomInfer.Numerics

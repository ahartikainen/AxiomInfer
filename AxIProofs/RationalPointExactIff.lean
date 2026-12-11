import AxiomInfer.Numerics.RationalInterval
set_option autoImplicit false
namespace AxiomInfer.Numerics

theorem rational_point_exact_iff (q : ℚ) (x : ℝ) : Contains (RatInterval.point q).real x ↔ x = (q : ℝ) := by
  change ((q : ℝ) ≤ x ∧ x ≤ (q : ℝ)) ↔ x = (q : ℝ)
  constructor
  · exact fun h => le_antisymm h.2 h.1
  · rintro rfl
    exact ⟨le_rfl,le_rfl⟩

end AxiomInfer.Numerics

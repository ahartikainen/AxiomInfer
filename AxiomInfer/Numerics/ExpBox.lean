import AxiomInfer.Numerics.ElementaryInterval

set_option autoImplicit false
namespace AxiomInfer.Numerics

/-- Exponential evaluated on an entire interval. Endpoint monotonicity
allows energy and weight enclosures without evaluating a rounded midpoint. -/
def expBox (x : RatInterval) (terms parts : Nat) : Option RatInterval := do
  let a ← expEnclose x.lo terms parts
  let b ← expEnclose x.hi terms parts
  return a.hull b

theorem exp_box_sound (x y : RatInterval) (terms parts : Nat) (r : ℝ)
    (hr : Contains x.real r) (hy : expBox x terms parts = some y) :
    Contains y.real (Real.exp r) := by
  unfold expBox at hy
  cases ha : expEnclose x.lo terms parts with
  | none => simp [ha] at hy
  | some a =>
    cases hb : expEnclose x.hi terms parts with
    | none => simp [ha,hb] at hy
    | some b =>
      simp [ha,hb] at hy
      rw [← hy]
      exact hull_monotone_sound a b _ _ _ (exp_enclose_sound _ _ _ _ ha)
        (exp_enclose_sound _ _ _ _ hb) (Real.exp_le_exp.mpr hr.1) (Real.exp_le_exp.mpr hr.2)

/-- Restrict a valid enclosure of a nonnegative real to nonnegative
endpoints. Useful when Taylor error crosses zero for positive weights. -/
def nonnegativeBox (a : RatInterval) : RatInterval :=
  ⟨max 0 a.lo,max 0 a.hi, max_le_max le_rfl a.ordered⟩

theorem nonnegative_box_sound (a : RatInterval) (x : ℝ) (hx : Contains a.real x) (hp : 0 ≤ x) :
    Contains (nonnegativeBox a).real x := by
  change (↑(max 0 a.lo) : ℝ) ≤ x ∧ x ≤ (↑(max 0 a.hi) : ℝ)
  push_cast
  exact ⟨max_le hp hx.1,hx.2.trans (le_max_right _ _)⟩

end AxiomInfer.Numerics

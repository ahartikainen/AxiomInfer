import AxiomInfer.MCMC.RMHMC.PolynomialModel
import AxiomInfer.MCMC.RMHMC.ZeroMetricBox
import AxiomInfer.MCMC.RMHMC.DiagonalMetric
import AxiomInfer.MCMC.HMC.IntervalTrajectory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped BigOperators

noncomputable def polyMass (e : PolyExpr) (alpha q : ℝ) : ℝ :=
  softAbs alpha (e.diff.diff.eval q)

noncomputable def polyMassRate (e : PolyExpr) (alpha q : ℝ) : ℝ :=
  deriv (softAbs alpha) (e.diff.diff.eval q) * e.diff.diff.diff.eval q

noncomputable def polyVelocity (e : PolyExpr) (alpha q r : ℝ) : ℝ := r / polyMass e alpha q

noncomputable def polyForce (e : PolyExpr) (alpha q r : ℝ) : ℝ :=
  e.diff.eval q + polyMassRate e alpha q * ((polyMass e alpha q)⁻¹ - (polyVelocity e alpha q r)^2) / 2

noncomputable def polyCross (e : PolyExpr) (alpha q r : ℝ) : ℝ :=
  -(polyMassRate e alpha q * (polyMass e alpha q)⁻¹ * polyVelocity e alpha q r)

noncomputable def polyEnergy (e : PolyExpr) (alpha q r : ℝ) : ℝ :=
  e.eval q + Real.log (polyMass e alpha q)/2 + r*polyVelocity e alpha q r/2

theorem polynomial_mass_derivative (e : PolyExpr) (alpha q : ℝ) (ha : 0 < alpha) :
    HasDerivAt (polyMass e alpha) (polyMassRate e alpha q) q := by
  exact ((softAbs_differentiable alpha ha (e.diff.diff.eval q)).hasDerivAt).comp q (poly_diff_sound e.diff.diff q)

theorem polynomial_force_derivative (e : PolyExpr) (alpha q r : ℝ) (ha : 0 < alpha) :
    HasDerivAt (fun x => polyEnergy e alpha x r) (polyForce e alpha q r) q := by
  have hp := softAbs_positive ha (e.diff.diff.eval q)
  have hm := diagonal_kinetic_hasDerivAt (polyMass e alpha) q (polyMassRate e alpha q) r
    (polynomial_mass_derivative e alpha q ha) hp
  have hh := HasDerivAt.add (poly_diff_sound e q) hm
  convert hh using 1
  · funext x
    unfold polyEnergy polyVelocity
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · unfold polyForce polyVelocity
    have hn : polyMass e alpha q ≠ 0 := hp.ne'
    field_simp [hn] <;> ring

theorem polynomial_velocity_derivative (e : PolyExpr) (alpha q r : ℝ) (ha : 0 < alpha) :
    HasDerivAt (fun x => polyEnergy e alpha q x) (polyVelocity e alpha q r) r := by
  have hh := (((hasDerivAt_id r).pow 2).div_const (2*polyMass e alpha q)).const_add
    (e.eval q+Real.log (polyMass e alpha q)/2)
  convert hh using 1
  · funext x
    unfold polyEnergy polyVelocity
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · unfold polyVelocity
    simp only [id_eq]
    ring

theorem polynomial_force_momentum_derivative (e : PolyExpr) (alpha q r : ℝ) (ha : 0 < alpha) :
    HasDerivAt (polyForce e alpha q) (polyCross e alpha q r) r := by
  have hh := (((((hasDerivAt_id r).div_const (polyMass e alpha q)).pow 2).const_sub
    (polyMass e alpha q)⁻¹).const_mul (polyMassRate e alpha q)).div_const 2
  have h := hh.const_add (e.diff.eval q)
  convert h using 1
  · rfl
  · unfold polyCross polyVelocity
    simp only [id_eq]
    ring

theorem polynomial_velocity_position_derivative (e : PolyExpr) (alpha q r : ℝ) (ha : 0 < alpha) :
    HasDerivAt (fun x => polyVelocity e alpha x r) (polyCross e alpha q r) q := by
  have h := (hasDerivAt_const q r).div (polynomial_mass_derivative e alpha q ha)
    (softAbs_positive ha _).ne'
  convert h using 1
  · rfl
  · unfold polyCross polyVelocity
    ring

noncomputable def polynomialForce {d : Nat} (e : SeparablePolynomial d) (alpha : ℝ) (q r : Vec d) : Vec d :=
  fun i => polyForce (e i) alpha (q i) (r i)

noncomputable def polynomialVelocity {d : Nat} (e : SeparablePolynomial d) (alpha : ℝ) (q r : Vec d) : Vec d :=
  fun i => polyVelocity (e i) alpha (q i) (r i)

noncomputable def polynomialEnergy {d : Nat} (e : SeparablePolynomial d) (alpha : ℝ) (z : Phase (Vec d)) : ℝ :=
  ∑ i, polyEnergy (e i) alpha (z.1 i) (z.2 i)

/-- The energy is the actual RMHMC energy of this polynomial model,
with the exact diagonal Hessian spectral witness, not a surrogate. -/
theorem polynomial_energy_eq {d : Nat} (e : SeparablePolynomial d) (alpha : ℝ) (ha : 0 < alpha) (z : Phase (Vec d)) :
    polynomialEnergy e alpha z = energy (polynomialModel e) (diagonalSoftAbsOps alpha ha (polynomialCurvature e)) z := by
  unfold polynomialEnergy polyEnergy energy polynomialModel polyVelocity polyMass HMC.dot
  simp only [polynomialCurvature, diagonalSoftAbsOps, neg_neg, diagonalVelocity, diagonalSoftAbsMass, Finset.sum_add_distrib, Finset.sum_div]
  rfl

theorem polynomial_force_even {d : Nat} (e : SeparablePolynomial d) (alpha : ℝ) (q r : Vec d) :
    polynomialForce e alpha q (-r) = polynomialForce e alpha q r := by
  funext i
  simp [polynomialForce,polyForce,polyVelocity,neg_div]

theorem polynomial_velocity_odd {d : Nat} (e : SeparablePolynomial d) (alpha : ℝ) (q r : Vec d) :
    polynomialVelocity e alpha q (-r) = -polynomialVelocity e alpha q r := by
  funext i
  simp [polynomialVelocity,polyVelocity,neg_div]

structure ScalarPhaseBox where
  mass : RatInterval
  force : RatInterval
  velocity : RatInterval
  cross : RatInterval
  deriving Repr

/-- Derive all force/velocity and cross-derivative enclosures from the
same expression tree and same SoftAbs mass. No AD or metric oracle is
supplied. The log determinant is only evaluated when needed for energy. -/
def polynomialPhaseBox (e : PolyExpr) (alpha : ℚ) (terms parts : Nat) (q r : RatInterval) : Option ScalarPhaseBox := do
  let m ← robustScalarMetricBox alpha terms parts (e.diff.diff.box q)
  let inv ← m.mass.recipPositive
  let dm := m.slope.mul (e.diff.diff.diff.box q)
  let v := r.mul inv
  let force := (e.diff.box q).add ((dm.mul (inv.sub (v.mul v))).mul (RatInterval.point (1/2)))
  return ⟨m.mass,force,v,((dm.mul inv).mul v).neg⟩

theorem polynomial_phase_box_sound (e : PolyExpr) (alpha : ℚ) (terms parts : Nat) (q r : RatInterval)
    (x y : ℝ) (hx : Contains q.real x) (hy : Contains r.real y) (o : ScalarPhaseBox)
    (ho : polynomialPhaseBox e alpha terms parts q r = some o) :
    Contains o.mass.real (polyMass e alpha x) ∧
    Contains o.force.real (polyForce e alpha x y) ∧
    Contains o.velocity.real (polyVelocity e alpha x y) ∧
    Contains o.cross.real (polyCross e alpha x y) := by
  unfold polynomialPhaseBox at ho
  cases hm : robustScalarMetricBox alpha terms parts (e.diff.diff.box q) with
  | none => simp [hm] at ho
  | some m =>
    cases hi : m.mass.recipPositive with
    | none => simp [hm,hi] at ho
    | some inv =>
      simp [hm,hi] at ho
      rw [← ho]
      obtain ⟨hM,hSlope⟩ := robust_scalar_metric_box_sound _ _ _ _ _ (poly_box_sound _ _ _ hx) _ hm
      have hI := rat_recip_positive_sound _ _ _ hM hi
      have hD := rat_mul_sound _ _ _ _ hSlope (poly_box_sound e.diff.diff.diff _ _ hx)
      have hV := rat_mul_sound _ _ _ _ hy hI
      have hV' : Contains (r.mul inv).real (polyVelocity e alpha x y) := by
        simpa [polyVelocity,polyMass,div_eq_mul_inv] using hV
      have hF := rat_add_sound _ _ _ _ (poly_box_sound e.diff _ _ hx)
        (rat_mul_sound _ _ _ _ (rat_mul_sound _ _ _ _ hD (rat_sub_sound _ _ _ _ hI (rat_mul_sound _ _ _ _ hV hV))) (rat_point_sound (1/2)))
      have hC := rat_neg_sound _ _ (rat_mul_sound _ _ _ _ (rat_mul_sound _ _ _ _ hD hI) hV)
      refine ⟨hM,?_,hV',?_⟩
      · convert hF using 1 <;> simp only [polyForce,polyMassRate,polyVelocity,polyMass,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv] <;> ring
      · convert hC using 1 <;> simp only [polyCross,polyMassRate,polyVelocity,polyMass,div_eq_mul_inv]

def polynomialScalarEnergyBox (e : PolyExpr) (alpha : ℚ) (terms parts fuel : Nat) (q r : RatInterval) : Option RatInterval := do
  let m ← polynomialPhaseBox e alpha terms parts q r
  let l ← logInterval m.mass terms parts fuel
  return ((e.box q).add (l.mul (RatInterval.point (1/2)))).add ((r.mul m.velocity).mul (RatInterval.point (1/2)))

theorem polynomial_scalar_energy_box_sound (e : PolyExpr) (alpha : ℚ) (terms parts fuel : Nat) (q r : RatInterval)
    (x y : ℝ) (hx : Contains q.real x) (hy : Contains r.real y) (o : RatInterval)
    (ho : polynomialScalarEnergyBox e alpha terms parts fuel q r = some o) :
    Contains o.real (polyEnergy e alpha x y) := by
  unfold polynomialScalarEnergyBox at ho
  cases hm : polynomialPhaseBox e alpha terms parts q r with
  | none => simp [hm] at ho
  | some m =>
    cases hl : logInterval m.mass terms parts fuel with
    | none => simp [hm,hl] at ho
    | some l =>
      simp [hm,hl] at ho
      rw [← ho]
      obtain ⟨hM,_,hV,_⟩ := polynomial_phase_box_sound _ _ _ _ _ _ _ _ hx hy _ hm
      have hL := log_interval_sound _ _ _ _ _ _ hM hl
      have hhalf : Contains (RatInterval.point (2⁻¹ : ℚ)).real ((2:ℝ)⁻¹) := by
        simpa using rat_point_sound (2⁻¹ : ℚ)
      have h := rat_add_sound _ _ _ _ (rat_add_sound _ _ _ _ (poly_box_sound e _ _ hx)
        (rat_mul_sound _ _ _ _ hL hhalf)) (rat_mul_sound _ _ _ _ (rat_mul_sound _ _ _ _ hy hV) hhalf)
      simpa only [polyEnergy, div_eq_mul_inv, one_div] using h

end AxiomInfer.RMHMC

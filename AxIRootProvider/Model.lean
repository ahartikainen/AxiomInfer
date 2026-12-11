import AxIRMProvider
import AxIRootProvider.Plan
import AxiomInfer.MCMC.RMHMC.CoupledImplicitJacobian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048

namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise Topology

structure RMRootConfig (d : Nat) where
  bits : Nat
  terms : Nat
  parts : Nat
  fuel : Nat
  alpha : ℚ
  evaluate : BoxVec d → Option (RMDerivativeBox d)
  guess : BoxMat d → RMSpectralGuess d

/-- The arithmetic path is tied to exactly the same model and positive
SoftAbs parameter as the force and velocity provider. -/
def RMRootConfig.Valid {d : Nat} {model : Model d} (c : RMRootConfig d)
    (s : SoftAbsProvider model) : Prop :=
  c.alpha = s.alpha ∧ ∃ E : RMBoxEvaluator s, c.evaluate = E.eval

def RMRootConfig.force {d : Nat} (c : RMRootConfig d) : BoxVec d → BoxVec d → Option (BoxVec d) :=
  rmBoxForce c.bits c.terms c.parts c.fuel c.alpha c.evaluate c.guess

def RMRootConfig.velocity {d : Nat} (c : RMRootConfig d) : BoxVec d → BoxVec d → Option (BoxVec d) :=
  rmBoxVelocity c.bits c.terms c.parts c.fuel c.alpha c.evaluate c.guess

/-- Both Jacobians use the certified inverse of the same metric and
whole-box bounds on its coordinate derivatives. No user-supplied
Jacobian or finite-difference estimate is accepted. -/
def rmRootGeometry {d : Nat} (c : RMRootConfig d) (q : BoxVec d) : Option (BoxMat d × (Fin d → BoxMat d)) := do
  if c.alpha ≤ 0 then none else
    let b ← c.evaluate q
    let g := c.guess b.negativeHessian
    let m ← approximateMetricBox c.bits c.alpha g.radius b.negativeHessian g.basis g.values
    let inv ← inverseLogdetBox c.bits c.terms c.parts c.fuel m
    return (inv.1,fun i => coarseMetricDerivativeBox (b.third i))

theorem rm_root_geometry_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (out : BoxMat d × (Fin d → BoxMat d)) (ho : rmRootGeometry c qb = some out) :
    matContains out.1 (s.metric q)⁻¹ ∧ ∀ i, matContains (out.2 i) (s.metricPartial q i) := by
  obtain ⟨ha,E,he⟩ := hc
  have hpos : 0 < c.alpha := ha.symm ▸ s.positive
  unfold rmRootGeometry at ho
  simp only [not_le.mpr hpos,ite_false,he] at ho
  cases hb : E.eval qb with
  | none => simp [hb] at ho
  | some b =>
    have hs := E.sound qb q b hq hb
    let g := c.guess b.negativeHessian
    rw [hb] at ho
    change (approximateMetricBox c.bits c.alpha g.radius b.negativeHessian g.basis g.values).bind _ = some out at ho
    cases hm : approximateMetricBox c.bits c.alpha g.radius b.negativeHessian g.basis g.values with
    | none => simp [hm] at ho
    | some m =>
      simp only [hm,Option.bind_some] at ho
      cases hi : inverseLogdetBox c.bits c.terms c.parts c.fuel m with
      | none => simp [hi] at ho
      | some inv =>
        simp [hi] at ho
        rw [← ho]
        have hg := approximate_metric_box_sound c.bits c.alpha g.radius hpos b.negativeHessian
          (negativeHessian s.bound q) hs.2.2.1 (s.hessianSymmetric q) g.basis g.values m hm
        have hg' : matContains m (s.metric q) := by
          rw [ha] at hg
          exact hg
        have hI := inverse_logdet_box_sound c.bits c.terms c.parts c.fuel m _ hg' inv hi
        refine ⟨hI.2.1,?_⟩
        intro i
        exact coarse_metric_derivative_box_sound (b.third i) (s.third q i) (hs.2.2.2 i)
          (hermitianBasis (s.hessianSymmetric q)) (s.hessianSymmetric q).eigenvalues (s.alpha : ℝ)
          (by exact_mod_cast s.positive)

def rmKickJacobian {d : Nat} (c : RMRootConfig d) (eps : ℚ) : RootJacobian d :=
  fun q _ r => (rmRootGeometry c q).map fun g => boxKickJacobian c.bits eps g.1 g.2 r

def rmDriftJacobian {d : Nat} (c : RMRootConfig d) (eps : ℚ) : RootJacobian d :=
  fun _ r x => (rmRootGeometry c x).map fun g => boxDriftJacobian c.bits eps g.1 g.2 r

theorem provider_kick_map_differentiable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (eps : ℝ) (q p r : Vec d) : DifferentiableAt ℝ (kickMap s.force eps q p) r := by
  apply differentiableAt_pi.mpr
  intro i
  have h := differentiableAt_pi.mp (dense_force_momentum_differentiable (s.bound.oracle.eval q)
    (s.metric q)⁻¹ (s.metricPartial q) r) i
  exact (h.const_mul (eps/2)).const_sub (p i)

/-- Full Frechet regularity of the metric is an explicit additional
obligation; coordinate partial derivatives alone do not imply it. -/
theorem provider_drift_map_differentiable {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℝ) (q r x : Vec d) :
    DifferentiableAt ℝ (driftMap s.velocity eps q r) x := by
  have hv : DifferentiableAt ℝ (fun y => (s.metric y)⁻¹.mulVec r) x := by
    apply differentiableAt_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      (model_matrix_inverse_entry_differentiable s.metric x (hmetric x)
        (provider_metric_det_positive s x).ne' i j).mul_const (r j))
  apply differentiableAt_pi.mpr
  intro i
  have h := differentiableAt_pi.mp hv i
  exact ((h.const_add (s.velocity q r i)).const_mul (eps/2)).const_add (q i)

theorem provider_kick_fderiv_entry {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (eps : ℝ) (q p r : Vec d) (i j : Fin d) :
    fderiv ℝ (kickMap s.force eps q p) r (Pi.single j (1:ℝ)) i =
      kickJacobianEntry eps (s.metric q)⁻¹ (s.metricPartial q) r i j := by
  have h := (provider_kick_map_differentiable s eps q p r).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (coordinate_path_derivative r j) (coordinate_path_zero r j).symm
  have hpath := kick_momentum_path eps (s.bound.oracle.eval q) p r (s.metric q)⁻¹ (s.metricPartial q) i j
  have hh := (hasDerivAt_pi.mp h i).unique hpath
  have he : (fun k : Fin d => if k = j then (1:ℝ) else 0) = Pi.single j (1:ℝ) := by
    funext k; by_cases hk : k = j <;> simp [hk]
  simpa only [he] using hh

theorem provider_drift_fderiv_entry {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℝ) (q r x : Vec d) (i j : Fin d) :
    fderiv ℝ (driftMap s.velocity eps q r) x (Pi.single j (1:ℝ)) i =
      driftJacobianEntry eps (s.metric x)⁻¹ (s.metricPartial x) r i j := by
  let G := fun t => s.metric (coordinatePath x j t)
  let D := s.metricPartial x j
  have h0 : G 0 = s.metric x := by simp [G,coordinate_path_zero]
  have hG : ∀ k l, HasDerivAt (fun t => G t k l) (D k l) 0 :=
    fun k l => hasDerivAt_pi.mp (hasDerivAt_pi.mp (provider_metric_path_derivative s x j) k) l
  have hn : (G 0).det ≠ 0 := by rw [h0]; exact (provider_metric_det_positive s x).ne'
  have hpath := drift_position_path eps G D 0 q (s.velocity q r) r hG hn i
  rw [h0] at hpath
  have h := (provider_drift_map_differentiable s hmetric eps q r x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (coordinate_path_derivative x j) (coordinate_path_zero x j).symm
  have hh := (hasDerivAt_pi.mp h i).unique hpath
  have he : (fun k : Fin d => if k = j then (1:ℝ) else 0) = Pi.single j (1:ℝ) := by
    funext k; by_cases hk : k = j <;> simp [hk]
  simpa only [he,driftJacobianEntry,D] using hh

theorem rm_kick_jacobian_valid {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (eps : ℚ) :
    AutomaticJacobianValid (kickMap s.force (eps : ℝ)) (rmKickJacobian c eps) := by
  intro a b x y hx _
  refine ⟨fun r => fderiv ℝ (kickMap s.force (eps : ℝ) x y) r,
    fun r => (provider_kick_map_differentiable s (eps : ℝ) x y r).hasFDerivAt,?_⟩
  intro rb out r hr ho i j
  unfold rmKickJacobian at ho
  cases hg : rmRootGeometry c a with
  | none => simp [hg] at ho
  | some g =>
    simp [hg] at ho
    rw [← ho,provider_kick_fderiv_entry]
    have h := rm_root_geometry_sound s c hc a x hx g hg
    exact box_kick_jacobian_sound c.bits eps g.1 g.2 rb _ _ r h.1 h.2 hr i j

theorem rm_drift_jacobian_valid {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℚ) :
    AutomaticJacobianValid (driftMap s.velocity (eps : ℝ)) (rmDriftJacobian c eps) := by
  intro a b x y _ hy
  refine ⟨fun q => fderiv ℝ (driftMap s.velocity (eps : ℝ) x y) q,
    fun q => (provider_drift_map_differentiable s hmetric (eps : ℝ) x y q).hasFDerivAt,?_⟩
  intro qb out q hq ho i j
  unfold rmDriftJacobian at ho
  cases hg : rmRootGeometry c qb with
  | none => simp [hg] at ho
  | some g =>
    simp [hg] at ho
    rw [← ho,provider_drift_fderiv_entry s hmetric]
    have h := rm_root_geometry_sound s c hc qb q hq g hg
    exact box_drift_jacobian_sound c.bits eps g.1 g.2 b _ _ y h.1 h.2 hy i j

theorem rm_config_force_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) : RootOracle s.force c.force := by
  obtain ⟨ha,E,he⟩ := hc
  unfold RMRootConfig.force
  rw [ha,he]
  exact rm_box_force_sound s E c.guess c.bits c.terms c.parts c.fuel

theorem rm_config_velocity_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) : RootOracle s.velocity c.velocity := by
  obtain ⟨ha,E,he⟩ := hc
  unfold RMRootConfig.velocity
  rw [ha,he]
  exact rm_box_velocity_sound s E c.guess c.bits c.terms c.parts c.fuel

end AxiomInfer.Provider

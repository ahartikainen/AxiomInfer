import AxiomInfer.MCMC.RMHMC.CertifiedDenseMetric
import AxiomInfer.MCMC.RMHMC.CoupledPolynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC
open scoped BigOperators Matrix.Norms.Elementwise

noncomputable def coupledMatrix {d : Nat} (e : MultiPoly d) (q : Vec d) : DenseMat d :=
  Matrix.of (coupledHessian e q)

noncomputable def coupledMatrixPartial {d : Nat} (e : MultiPoly d) (q : Vec d) (i : Fin d) : DenseMat d :=
  Matrix.of fun j k => coupledThird e q j k i

noncomputable def coupledCoordinatePath {d : Nat} (q : Vec d) (i : Fin d) (t : ℝ) : Vec d :=
  fun j => q j + t * (if j = i then 1 else 0)

theorem coupled_coordinate_path_zero {d : Nat} (q : Vec d) (i : Fin d) :
    coupledCoordinatePath q i 0 = q := by funext j; simp [coupledCoordinatePath]

theorem coupled_coordinate_path_derivative {d : Nat} (q : Vec d) (i : Fin d) :
    HasDerivAt (coupledCoordinatePath q i) (fun j => if j = i then 1 else 0) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  simpa [coupledCoordinatePath] using ((hasDerivAt_id' (0 : ℝ)).mul_const (if j = i then 1 else 0 : ℝ)).const_add (q j)

theorem coupled_matrix_path_derivative {d : Nat} (e : MultiPoly d) (q : Vec d) (i : Fin d) :
    HasDerivAt (fun t => coupledMatrix e (coupledCoordinatePath q i t)) (coupledMatrixPartial e q i) 0 := by
  have h := (coupled_hessian_derivative e q).comp_hasDerivAt_of_eq 0
    (coupled_coordinate_path_derivative q i) (coupled_coordinate_path_zero q i).symm
  have he : coupledHessianLinear e q (fun j => if j = i then 1 else 0) = coupledMatrixPartial e q i := by
    funext j k
    rw [coupled_hessian_linear_apply]
    simp [coupledMatrixPartial,mul_ite]
  rw [he] at h
  exact h

noncomputable def coupledMetric {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) : DenseMat d :=
  spectralFunction (softAbs alpha) (coupledMatrix e q)

noncomputable def coupledMetricPartial {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) (i : Fin d) : DenseMat d :=
  let h := coupled_hessian_hermitian e q
  spectralDifferential (hermitianBasis h) h.eigenvalues (softAbs alpha) (coupledMatrixPartial e q i)

/-- The derivative is along the actual polynomial Hessian path. No
smoothness or identification of individual eigenvectors is assumed. -/
theorem coupled_metric_path_witness {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha)
    (q : Vec d) (i : Fin d) (B : OrthogonalBasis d) (s : Vec d)
    (hs : coupledMatrix e q = spectralCompose B.U s) :
    HasDerivAt (fun t => coupledMetric e alpha (coupledCoordinatePath q i t))
      (spectralDifferential B s (softAbs alpha) (coupledMatrixPartial e q i)) 0 := by
  have hA : (coupledMatrix e q).IsHermitian := coupled_hessian_hermitian e q
  have h := (symmetric_spectral_hasFDerivWithinAt (softAbs alpha) (softAbs_differentiable alpha ha)
    (coupledMatrix e q) hA B s hs).comp_hasFDerivAt_of_eq 0
      (coupled_matrix_path_derivative e q i).hasFDerivAt
      (Filter.Eventually.of_forall fun t => coupled_hessian_hermitian e (coupledCoordinatePath q i t))
      (by rw [coupled_coordinate_path_zero])
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    Function.comp_def, coupledMetric] using h.hasDerivAt

theorem coupled_metric_path_derivative {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha)
    (q : Vec d) (i : Fin d) :
    HasDerivAt (fun t => coupledMetric e alpha (coupledCoordinatePath q i t)) (coupledMetricPartial e alpha q i) 0 :=
  coupled_metric_path_witness e alpha ha q i _ _ (hermitian_spectral_witness (coupled_hessian_hermitian e q))

/-- A certified exact rational spectral witness may use the refined
coefficient boxes, even at repeated eigenvalues. Derivative uniqueness
is on the actual polynomial path, not on nonsymmetric perturbations. -/
theorem coupled_metric_partial_witness {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha)
    (q : Vec d) (i : Fin d) (B : OrthogonalBasis d) (s : Vec d)
    (hs : coupledMatrix e q = spectralCompose B.U s) :
    spectralDifferential B s (softAbs alpha) (coupledMatrixPartial e q i) = coupledMetricPartial e alpha q i :=
  (coupled_metric_path_witness e alpha ha q i B s hs).unique (coupled_metric_path_derivative e alpha ha q i)

/-- Only use the candidate as an actual eigenbasis after a zero-residual
certificate. Otherwise retain the basis-independent derivative bound. -/
def checkedMetricPartialBox {d : Nat} (bits terms parts : Nat) (alpha : ℚ)
    (a E : BoxMat d) (c : DenseSpectralCandidate d) : BoxMat d :=
  if spectralResidualCheck a c.basis c.values 0 then
    refinedSpectralDerivativeBox bits terms parts alpha (pointMatrix c.basis) (fun i => RatInterval.point (c.values i)) E
  else coarseMetricDerivativeBox E

theorem checked_coupled_metric_partial_box_sound {d : Nat} (bits terms parts : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (e : MultiPoly d) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q) (i : Fin d) (c : DenseSpectralCandidate d) :
    let b := coupledDerivativeBox e qb
    matContains (checkedMetricPartialBox bits terms parts alpha b.hessian (fun j k => b.third j k i) c)
      (coupledMetricPartial e (alpha : ℝ) q i) := by
  dsimp only
  let b := coupledDerivativeBox e qb
  have hd := coupled_derivative_box_sound e qb q hq
  have hA : matContains b.hessian (coupledMatrix e q) := hd.2.2.1
  have hE : matContains (fun j k => b.third j k i) (coupledMatrixPartial e q i) := fun j k => hd.2.2.2 j k i
  unfold checkedMetricPartialBox
  split
  next hc =>
    obtain ⟨B,hB,hs⟩ := zero_spectral_residual_exact b.hessian (coupledMatrix e q) hA c.basis c.values hc
    rw [← coupled_metric_partial_witness e (alpha : ℝ) (by exact_mod_cast ha) q i B _ hs]
    apply refined_spectral_derivative_box_sound bits terms parts alpha ha _ _ _ B _ _ _ _ hE
    · rw [hB]; exact fun j k => rat_point_sound (c.basis j k)
    · exact fun j => rat_point_sound (c.values j)
  next =>
    exact coarse_metric_derivative_box_sound _ _ hE _ _ _ (by exact_mod_cast ha)

noncomputable def coupledDenseForce {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q r : Vec d) : Vec d :=
  denseForceFormula (coupledGradient e q) (coupledMetric e alpha q)⁻¹ (coupledMetricPartial e alpha q) r

noncomputable def coupledDenseVelocity {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q r : Vec d) : Vec d :=
  (coupledMetric e alpha q)⁻¹.mulVec r

noncomputable def coupledDenseEnergy {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q r : Vec d) : ℝ :=
  e.eval q + Real.log (coupledMetric e alpha q).det / 2 + dot r (coupledDenseVelocity e alpha q r) / 2

structure CoupledDensePhaseBox (d : Nat) where
  candidate : DenseSpectralCandidate d
  metric : BoxMat d
  inverse : BoxMat d
  metricPartial : Fin d → BoxMat d
  force : BoxVec d
  velocity : BoxVec d
  logdet : RatInterval
  energy : RatInterval

/-- Derive the entire dense Hamiltonian numerical interface from one
polynomial tree. The caller supplies only rational rotations and finite
precision budgets; determinant certification may fail explicitly. -/
def coupledDensePhaseBox {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ)
    (e : MultiPoly d) (qb rb : BoxVec d) (rs : List (Rotation d)) : Option (CoupledDensePhaseBox d) := do
  let b := coupledDerivativeBox e qb
  let c := wholeBoxSpectralCandidate b.hessian rs
  let m ← refinedDenseMetricBox bits terms parts alpha b.hessian c
  let (inv,ld) ← inverseLogdetBox bits terms parts fuel m
  let D := fun i => checkedMetricPartialBox bits terms parts alpha b.hessian (fun j k => b.third j k i) c
  let (f,v) := boxDenseForce bits b.gradient inv D rb
  let H := (b.potential.add (ld.mul (RatInterval.point (1/2)))).add
    ((vectorDot bits rb v).mul (RatInterval.point (1/2)))
  return ⟨c,m,inv,D,f,v,ld,H⟩

theorem coupled_dense_phase_box_sound {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (e : MultiPoly d) (qb rb : BoxVec d) (q r : Vec d) (hq : boxContains qb q) (hr : boxContains rb r)
    (rs : List (Rotation d)) (o : CoupledDensePhaseBox d)
    (ho : coupledDensePhaseBox bits terms parts fuel alpha e qb rb rs = some o) :
    matContains o.metric (coupledMetric e (alpha : ℝ) q) ∧
    matContains o.inverse (coupledMetric e (alpha : ℝ) q)⁻¹ ∧
    (∀ i, matContains (o.metricPartial i) (coupledMetricPartial e (alpha : ℝ) q i)) ∧
    boxContains o.force (coupledDenseForce e (alpha : ℝ) q r) ∧
    boxContains o.velocity (coupledDenseVelocity e (alpha : ℝ) q r) ∧
    Contains o.logdet.real (Real.log (coupledMetric e (alpha : ℝ) q).det) ∧
    Contains o.energy.real (coupledDenseEnergy e (alpha : ℝ) q r) := by
  let b := coupledDerivativeBox e qb
  let c := wholeBoxSpectralCandidate b.hessian rs
  let D := fun i => checkedMetricPartialBox bits terms parts alpha b.hessian (fun j k => b.third j k i) c
  have hd := coupled_derivative_box_sound e qb q hq
  have hD (i : Fin d) : matContains (D i) (coupledMetricPartial e (alpha : ℝ) q i) :=
    checked_coupled_metric_partial_box_sound bits terms parts alpha ha e qb q hq i c
  -- Explicit bind form keeps the chosen basis and all boxes identical.
  change ((refinedDenseMetricBox bits terms parts alpha b.hessian c).bind fun m =>
    (inverseLogdetBox bits terms parts fuel m).bind fun p =>
      let fv := boxDenseForce bits b.gradient p.1 D rb
      some ⟨c,m,p.1,D,fv.1,fv.2,p.2,(b.potential.add (p.2.mul (RatInterval.point (1/2)))).add
        ((vectorDot bits rb fv.2).mul (RatInterval.point (1/2)))⟩) = some o at ho
  cases hm : refinedDenseMetricBox bits terms parts alpha b.hessian c with
  | none => simp [hm] at ho
  | some m =>
    simp only [hm,Option.bind_some] at ho
    cases hi : inverseLogdetBox bits terms parts fuel m with
    | none => simp [hi] at ho
    | some p =>
      simp [hi] at ho
      rw [← ho]
      have hM : matContains m (coupledMetric e (alpha : ℝ) q) :=
        refined_dense_metric_box_sound bits terms parts alpha ha b.hessian (coupledMatrix e q) hd.2.2.1
          (coupled_hessian_hermitian e q) c m hm
      have hI := inverse_logdet_box_sound bits terms parts fuel m _ hM p hi
      have hf := box_dense_force_sound bits b.gradient rb p.1 D (coupledGradient e q) r
        (coupledMetric e (alpha : ℝ) q)⁻¹ (coupledMetricPartial e (alpha : ℝ) q) hd.2.1 hr hI.2.1 hD
      refine ⟨hM,hI.2.1,hD,hf.1,hf.2,hI.2.2,?_⟩
      have hhalf : Contains (RatInterval.point (1/2)).real ((1:ℝ)/2) := by norm_num [RatInterval.point,RatInterval.real,Contains]
      have hkin := vector_dot_sound bits _ _ _ _ hr hf.2
      have hres := rat_add_sound _ _ _ _ (rat_add_sound _ _ _ _ hd.1 (rat_mul_sound _ _ _ _ hI.2.2 hhalf))
        (rat_mul_sound _ _ _ _ hkin hhalf)
      convert hres using 1
      · simp only [one_div] <;> rfl
      · unfold coupledDenseEnergy coupledDenseVelocity dot
        ring

end AxiomInfer.RMHMC

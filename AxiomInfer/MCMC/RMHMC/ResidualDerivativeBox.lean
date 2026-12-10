import AxiomInfer.MCMC.RMHMC.CertifiedDenseMetric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC
open scoped BigOperators Matrix.Norms.Elementwise

/-- The hull covers the true spectrum, not just the candidate spectrum.
The dimension-zero branch is vacuous for every eigenvalue statement. -/
def candidateSpectrumHull {d : Nat} (c : DenseSpectralCandidate d) : RatInterval :=
  if h : 0 < d then
    let hn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,h⟩,Finset.mem_univ _⟩
    let l := Finset.univ.inf' hn c.values
    let u := Finset.univ.sup' hn c.values
    inflate ⟨l,u,(Finset.inf'_le c.values (Finset.mem_univ (⟨0,h⟩ : Fin d))).trans
      (Finset.le_sup' c.values (Finset.mem_univ (⟨0,h⟩ : Fin d)))⟩ ((d : ℚ)^3*c.radius)
  else RatInterval.point 0

theorem candidate_spectrum_hull_sound {d : Nat} (a : BoxMat d) (X : DenseMat d) (hx : matContains a X)
    (hH : X.IsHermitian) (c : DenseSpectralCandidate d)
    (hc : spectralResidualCheck a c.basis c.values c.radius = true) (j : Fin d) :
    Contains (candidateSpectrumHull c).real (hH.eigenvalues j) := by
  obtain ⟨i,hi⟩ := checked_candidate_value_coverage a X hx hH c hc j
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  unfold candidateSpectrumHull
  rw [dif_pos hd]
  apply inflate_sound _ (c.values i : ℝ) _ _
  · constructor
    · change ((Finset.univ.inf' (⟨⟨0,hd⟩,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty) c.values : ℚ) : ℝ) ≤ (c.values i : ℝ)
      exact_mod_cast (Finset.inf'_le c.values (Finset.mem_univ i))
    · change (c.values i : ℝ) ≤ ((Finset.univ.sup' (⟨⟨0,hd⟩,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty) c.values : ℚ) : ℝ)
      exact_mod_cast (Finset.le_sup' c.values (Finset.mem_univ i))
  · push_cast
    exact hi

/-- Intersection can only shrink its first interval. Empty intersections
are treated as a fallback, never as a purported certificate. -/
def intersectDerivativeBox (a b : RatInterval) : RatInterval :=
  if h : max a.lo b.lo ≤ min a.hi b.hi then
    ⟨max a.lo b.lo,min a.hi b.hi,h⟩
  else a

theorem intersect_derivative_box_sound (a b : RatInterval) (x : ℝ)
    (ha : Contains a.real x) (hb : Contains b.real x) : Contains (intersectDerivativeBox a b).real x := by
  unfold intersectDerivativeBox
  split
  · change (↑(max a.lo b.lo) : ℝ) ≤ x ∧ x ≤ (↑(min a.hi b.hi) : ℝ)
    push_cast
    exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩
  · exact ha

theorem intersect_derivative_box_subset (a b : RatInterval) :
    a.lo ≤ (intersectDerivativeBox a b).lo ∧ (intersectDerivativeBox a b).hi ≤ a.hi := by
  unfold intersectDerivativeBox
  split
  · exact ⟨le_max_left _ _,min_le_left _ _⟩
  · exact ⟨le_rfl,le_rfl⟩

/-- A common scalar divided-difference interval controls the matrix
Frechet derivative after subtracting its scalar center times the input.
No approximation or matching of eigenvector columns is involved. -/
theorem spectral_differential_center_bound {d : Nat} (B : OrthogonalBasis d) (s : Vec d)
    (f : ℝ → ℝ) (E : DenseMat d) (center radius : ℝ) (hr : 0 ≤ radius)
    (h : ∀ i j, |scalarDivDiff f (s i) (s j)-center| ≤ radius) :
    ‖spectralDifferential B s f E - center • E‖ ≤ (d : ℝ)^4*radius*‖E‖ := by
  let R := B.U.transpose*E*B.U
  let W : DenseMat d := Matrix.of fun i j => (scalarDivDiff f (s i) (s j)-center)*R i j
  have hW : ‖W‖ ≤ radius*‖R‖ := by
    apply (Matrix.norm_le_iff (by positivity)).2
    intro i j
    change ‖(scalarDivDiff f (s i) (s j)-center)*R i j‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (h i j) (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm R (i := i) (j := j)) (abs_nonneg _) hr
  have hE : center • E = B.U * (center • R) * B.U.transpose := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    dsimp [R]
    rw [mixed_recover B B E]
  rw [spectral_diff_apply,hE,← Matrix.sub_mul,← Matrix.mul_sub]
  have he : (Matrix.of fun i j => scalarDivDiff f (s i) (s j)*R i j) - center • R = W := by
    ext i j
    simp [W,Matrix.smul_apply,sub_mul]
  change ‖B.U * ((Matrix.of fun i j => scalarDivDiff f (s i) (s j)*R i j) - center • R) * B.U.transpose‖ ≤ _
  rw [he]
  have hrec : ‖B.U*W*B.U.transpose‖ ≤ (d : ℝ)^2*‖W‖ := by
    simpa [transposeBasis] using mixed_norm_bound (transposeBasis B) (transposeBasis B) W
  calc
    _ ≤ (d : ℝ)^2*‖W‖ := hrec
    _ ≤ (d : ℝ)^2*(radius*‖R‖) := mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ (d : ℝ)^2*(radius*((d : ℝ)^2*‖E‖)) := by gcongr; exact mixed_norm_bound B B E
    _ = _ := by ring

def centeredMetricDerivativeBox {d : Nat} (slope : RatInterval) (e : BoxMat d) : BoxMat d :=
  fun i j => inflate ((RatInterval.point slope.midpoint).mul (e i j))
    ((d : ℚ)^4*(slope.width/2)*matrixAbsBudget e)

theorem centered_metric_derivative_box_sound {d : Nat} (B : OrthogonalBasis d) (s : Vec d) (f : ℝ → ℝ)
    (e : BoxMat d) (E : DenseMat d) (he : matContains e E) (slope : RatInterval)
    (hs : ∀ i j, Contains slope.real (scalarDivDiff f (s i) (s j))) :
    matContains (centeredMetricDerivativeBox slope e) (spectralDifferential B s f E) := by
  have hr : 0 ≤ slope.width/2 := by unfold RatInterval.width; linarith [slope.ordered]
  have hdd (i j : Fin d) : |scalarDivDiff f (s i) (s j)-(slope.midpoint : ℝ)| ≤ ((slope.width/2 : ℚ) : ℝ) := by
    have hl := (hs i j).1
    have hu := (hs i j).2
    change (slope.lo : ℝ) ≤ _ at hl
    change _ ≤ (slope.hi : ℝ) at hu
    rw [abs_le]
    unfold RatInterval.midpoint RatInterval.width
    push_cast
    constructor <;> linarith
  have h := spectral_differential_center_bound B s f E (slope.midpoint : ℝ) ((slope.width/2 : ℚ) : ℝ)
    (by exact_mod_cast hr) hdd
  intro i j
  unfold centeredMetricDerivativeBox
  apply inflate_sound _ _ _ _ (rat_mul_sound _ _ _ _ (rat_point_sound slope.midpoint) (he i j))
  have hb := (Matrix.norm_apply_le_norm (spectralDifferential B s f E - (slope.midpoint : ℝ) • E) (i := i) (j := j)).trans h
  rw [Real.norm_eq_abs] at hb
  change |spectralDifferential B s f E i j-(slope.midpoint : ℝ)*E i j| ≤ _ at hb
  push_cast
  have hrr : 0 ≤ (slope.width : ℝ) / 2 := by exact_mod_cast hr
  have hnonneg : 0 ≤ (d : ℝ)^4*((slope.width : ℝ)/2) := mul_nonneg (by positivity) hrr
  rw [Rat.cast_div, Rat.cast_ofNat] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (matrix_abs_budget_sound e E he) hnonneg)

/-- Use a residual-aware spectral range to refine the earlier global
bound. Intersect with the previous enclosure so it never widens. -/
def residualAwareMetricDerivativeBox {d : Nat} (terms parts : Nat) (alpha : ℚ)
    (a e : BoxMat d) (c : DenseSpectralCandidate d) : BoxMat d :=
  if spectralResidualCheck a c.basis c.values c.radius then
    let range := candidateSpectrumHull c
    let slope := intersectDerivativeBox coarseSoftAbsDD (softAbsHullDD alpha terms parts range range)
    fun i j => intersectDerivativeBox (coarseMetricDerivativeBox e i j) (centeredMetricDerivativeBox slope e i j)
  else coarseMetricDerivativeBox e

theorem residual_aware_metric_derivative_box_sound {d : Nat} (terms parts : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (a e : BoxMat d) (X E : DenseMat d) (hx : matContains a X) (he : matContains e E) (hH : X.IsHermitian)
    (c : DenseSpectralCandidate d) :
    matContains (residualAwareMetricDerivativeBox terms parts alpha a e c)
      (spectralDifferential (hermitianBasis hH) hH.eigenvalues (softAbs (alpha : ℝ)) E) := by
  have hc := coarse_metric_derivative_box_sound e E he (hermitianBasis hH) hH.eigenvalues (alpha : ℝ) (by exact_mod_cast ha)
  unfold residualAwareMetricDerivativeBox
  split
  next hcheck =>
    let range := candidateSpectrumHull c
    let slope := intersectDerivativeBox coarseSoftAbsDD (softAbsHullDD alpha terms parts range range)
    have hr (i : Fin d) := candidate_spectrum_hull_sound a X hx hH c hcheck i
    have hs (i j : Fin d) : Contains slope.real (scalarDivDiff (softAbs (alpha : ℝ)) (hH.eigenvalues i) (hH.eigenvalues j)) :=
      intersect_derivative_box_sound _ _ _ (coarse_softabs_dd_sound _ _ _ (by exact_mod_cast ha))
        (softabs_hull_dd_sound alpha terms parts range range _ _ ha (hr i) (hr j))
    have hnew := centered_metric_derivative_box_sound (hermitianBasis hH) hH.eigenvalues _ e E he slope hs
    exact fun i j => intersect_derivative_box_sound _ _ _ (hc i j) (hnew i j)
  next => exact hc

theorem residual_aware_metric_derivative_box_subset {d : Nat} (terms parts : Nat) (alpha : ℚ)
    (a e : BoxMat d) (c : DenseSpectralCandidate d) (i j : Fin d) :
    (coarseMetricDerivativeBox e i j).lo ≤ (residualAwareMetricDerivativeBox terms parts alpha a e c i j).lo ∧
      (residualAwareMetricDerivativeBox terms parts alpha a e c i j).hi ≤ (coarseMetricDerivativeBox e i j).hi := by
  unfold residualAwareMetricDerivativeBox
  split
  · exact intersect_derivative_box_subset _ _
  · exact ⟨le_rfl,le_rfl⟩

end AxiomInfer.RMHMC

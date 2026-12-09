import AxiomInfer.MCMC.RMHMC.SpectralNumericalDerivative
import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise

/-- Rational parametrization of a plane rotation. The denominator is
strictly positive for every finite rational parameter. -/
def rationalRotation {d : Nat} (i j : Fin d) (t : ℚ) : RatMat d := Matrix.of fun a b =>
  if i = j then (if a = b then 1 else 0) else
  if a = i ∧ b = i ∨ a = j ∧ b = j then (1-t^2)/(1+t^2)
  else if a = i ∧ b = j then -2*t/(1+t^2)
  else if a = j ∧ b = i then 2*t/(1+t^2)
  else if a = b then 1 else 0

theorem rotation_scalar_identity (t : ℚ) : ((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 = 1 := by
  have h : (1+t^2 : ℚ) ≠ 0 := by positivity
  field_simp [h]
  ring

def orthogonalCheck {d : Nat} (U : RatMat d) : Bool := decide (U.transpose*U = 1 ∧ U*U.transpose = 1)

theorem orthogonal_check_sound {d : Nat} (U : RatMat d) (h : orthogonalCheck U = true) :
    ∃ B : OrthogonalBasis d, B.U = castMat U := by
  have hh : U.transpose*U = 1 ∧ U*U.transpose = 1 := of_decide_eq_true h
  have hl := congrArg castMat hh.1
  have hr := congrArg castMat hh.2
  rw [cast_mat_mul,cast_mat_transpose,cast_mat_one] at hl hr
  exact ⟨⟨castMat U,hl,hr⟩,rfl⟩

def rotatedMatrix {d : Nat} (A U : RatMat d) : RatMat d := U.transpose*A*U

def offDiagonalScore {d : Nat} (A U : RatMat d) : ℚ := ∑ i, ∑ j, if i = j then 0 else (rotatedMatrix A U i j)^2

theorem off_diagonal_score_nonneg {d : Nat} (A U : RatMat d) : 0 ≤ offDiagonalScore A U := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity

structure Rotation (d : Nat) where
  i : Fin d
  j : Fin d
  t : ℚ

def improveSpectral {d : Nat} (A U : RatMat d) (r : Rotation d) : RatMat d :=
  let candidate := U*rationalRotation r.i r.j r.t
  if orthogonalCheck candidate && decide (offDiagonalScore A candidate < offDiagonalScore A U) then candidate else U

theorem improve_spectral_orthogonal {d : Nat} (A U : RatMat d) (r : Rotation d) (h : orthogonalCheck U = true) :
    orthogonalCheck (improveSpectral A U r) = true := by
  unfold improveSpectral
  dsimp only
  split
  next hh => exact (Bool.and_eq_true_iff.mp hh).1
  next => exact h

theorem improve_spectral_monotone {d : Nat} (A U : RatMat d) (r : Rotation d) :
    offDiagonalScore A (improveSpectral A U r) ≤ offDiagonalScore A U := by
  unfold improveSpectral
  dsimp only
  split
  next hh => exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2).le
  next => rfl

/-- Bounded Jacobi-style sweep over candidate angles. There is no
unproved promise that an arbitrary finite angle grid achieves a given
residual. Check the residual on the returned exact rational basis. -/
def spectralSweep {d : Nat} (A : RatMat d) : List (Rotation d) → RatMat d → RatMat d
  | [], U => U
  | r::rest,U => spectralSweep A rest (improveSpectral A U r)

theorem spectral_sweep_orthogonal {d : Nat} (A U : RatMat d) (rs : List (Rotation d)) (h : orthogonalCheck U = true) :
    orthogonalCheck (spectralSweep A rs U) = true := by
  induction rs generalizing U with
  | nil => exact h
  | cons r rs ih => exact ih _ (improve_spectral_orthogonal A U r h)

theorem spectral_sweep_monotone {d : Nat} (A U : RatMat d) (rs : List (Rotation d)) :
    offDiagonalScore A (spectralSweep A rs U) ≤ offDiagonalScore A U := by
  induction rs generalizing U with
  | nil => rfl
  | cons r rest ih => exact (ih (improveSpectral A U r)).trans (improve_spectral_monotone A U r)

def spectralCandidate {d : Nat} (A : RatMat d) (rs : List (Rotation d)) : RatMat d × (Fin d → ℚ) :=
  let U := spectralSweep A rs 1
  (U,fun i => rotatedMatrix A U i i)

theorem spectral_candidate_orthogonal {d : Nat} (A : RatMat d) (rs : List (Rotation d)) :
    orthogonalCheck (spectralCandidate A rs).1 = true := by
  apply spectral_sweep_orthogonal
  simp [orthogonalCheck]

def rationalSpectralMatrix {d : Nat} (U : RatMat d) (s : Fin d → ℚ) : RatMat d := U*Matrix.diagonal s*U.transpose

/-- Verify a backward residual against EVERY matrix in the input box,
not just the midpoints used to construct the candidate. -/
def spectralResidualCheck {d : Nat} (A : BoxMat d) (U : RatMat d) (s : Fin d → ℚ) (delta : ℚ) : Bool :=
  orthogonalCheck U && decide (0 ≤ delta ∧ ∀ i j,
    rationalSpectralMatrix U s i j-delta ≤ (A i j).lo ∧ (A i j).hi ≤ rationalSpectralMatrix U s i j+delta)

theorem spectral_residual_sound {d : Nat} (A : BoxMat d) (X : DenseMat d) (hX : matContains A X)
    (U : RatMat d) (s : Fin d → ℚ) (delta : ℚ) (h : spectralResidualCheck A U s delta = true) :
    ∃ B : OrthogonalBasis d, B.U = castMat U ∧ 0 ≤ (delta : ℝ) ∧
      ∀ i j, |X i j-spectralCompose B.U (fun k => (s k : ℝ)) i j| ≤ (delta : ℝ) := by
  have hh := Bool.and_eq_true_iff.mp h
  obtain ⟨B,hB⟩ := orthogonal_check_sound U hh.1
  have hr : 0 ≤ delta ∧ ∀ i j, rationalSpectralMatrix U s i j-delta ≤ (A i j).lo ∧
      (A i j).hi ≤ rationalSpectralMatrix U s i j+delta := of_decide_eq_true hh.2
  refine ⟨B,hB,by exact_mod_cast hr.1,?_⟩
  intro i j
  have he : spectralCompose B.U (fun k => (s k : ℝ)) = castMat (rationalSpectralMatrix U s) := by
    rw [hB,rationalSpectralMatrix,cast_mat_mul,cast_mat_mul,cast_mat_diagonal,cast_mat_transpose]; rfl
  rw [he]
  have hl : ((rationalSpectralMatrix U s i j : ℚ) : ℝ)-(delta : ℝ) ≤ ((A i j).lo : ℝ) := by exact_mod_cast (hr.2 i j).1
  have hu : ((A i j).hi : ℝ) ≤ ((rationalSpectralMatrix U s i j : ℚ) : ℝ)+(delta : ℝ) := by exact_mod_cast (hr.2 i j).2
  apply abs_le.mpr
  change -(delta : ℝ) ≤ X i j-(rationalSpectralMatrix U s i j : ℝ) ∧ X i j-(rationalSpectralMatrix U s i j : ℝ) ≤ delta
  have hxl : ((A i j).lo : ℝ) ≤ X i j := (hX i j).1
  have hxu : X i j ≤ ((A i j).hi : ℝ) := (hX i j).2
  exact ⟨by linarith only [hl,hxl],by linarith only [hu,hxu]⟩

theorem spectral_compose_hermitian {d : Nat} (U : DenseMat d) (s : Vec d) : (spectralCompose U s).IsHermitian := by
  unfold Matrix.IsHermitian spectralCompose
  simp [Matrix.conjTranspose_mul,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc]

/-- Inflation transfers a certified approximate matrix function to the
true symmetric matrix via a global SoftAbs backward-error bound. -/
def inflate (a : RatInterval) (radius : ℚ) : RatInterval := a.add ⟨-|radius|,|radius|,by linarith [abs_nonneg radius]⟩

theorem inflate_sound (a : RatInterval) (x y : ℝ) (r : ℚ) (hx : Contains a.real x) (h : |y-x| ≤ (r : ℝ)) :
    Contains (inflate a r).real y := by
  have hr : Contains (⟨-|r|,|r|,by linarith [abs_nonneg r]⟩ : RatInterval).real (y-x) := by
    have hb := abs_le.mp h
    have hr : (r : ℝ) ≤ |(r : ℝ)| := le_abs_self _
    change (↑(-|r|) : ℝ) ≤ y-x ∧ y-x ≤ (↑|r| : ℝ)
    push_cast
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  simpa [inflate] using rat_add_sound a _ x (y-x) hx hr

def pointMatrix {d : Nat} (U : RatMat d) : BoxMat d := fun i j => RatInterval.point (U i j)

def diagonalBoxes {d : Nat} (s : Fin d → RatInterval) : BoxMat d := fun i j => if i = j then s i else RatInterval.point 0

theorem diagonal_boxes_sound {d : Nat} (s : Fin d → RatInterval) (x : Vec d) (h : ∀ i, Contains (s i).real (x i)) :
    matContains (diagonalBoxes s) (Matrix.diagonal x) := by
  intro i j
  by_cases he : i = j
  · subst j; simpa [diagonalBoxes] using h i
  · simpa [diagonalBoxes,Matrix.diagonal_apply,he] using rat_point_sound 0

def approximateMetricBox {d : Nat} (p : Nat) (alpha delta : ℚ) (A : BoxMat d) (U : RatMat d) (s : Fin d → ℚ) : Option (BoxMat d) := do
  if spectralResidualCheck A U s delta then
    let masses ← HMC.gatherOptions (fun i => softAbsCoarseBox alpha (RatInterval.point (s i)))
    let metric := boxMatMul p (boxMatMul p (pointMatrix U) (diagonalBoxes masses)) (pointMatrix U.transpose)
    return fun i j => inflate (metric i j) ((d : ℚ)^4*delta)
  else none

theorem approximate_metric_box_sound {d : Nat} (p : Nat) (alpha delta : ℚ) (ha : 0 < alpha)
    (A : BoxMat d) (X : DenseMat d) (hX : matContains A X) (hH : X.IsHermitian)
    (U : RatMat d) (s : Fin d → ℚ) (out : BoxMat d) (h : approximateMetricBox p alpha delta A U s = some out) :
    matContains out (spectralFunction (softAbs (alpha : ℝ)) X) := by
  unfold approximateMetricBox at h
  split at h
  next hc =>
    obtain ⟨B,hB,hd,hr⟩ := spectral_residual_sound A X hX U s delta hc
    let sR : Vec d := fun i => s i
    let X0 := spectralCompose B.U sR
    have hH0 := spectral_compose_hermitian B.U sR
    have hback := softabs_backward_error (alpha : ℝ) (by exact_mod_cast ha) X X0 hH hH0 (delta : ℝ) hd hr
    cases hm : HMC.gatherOptions (fun i => softAbsCoarseBox alpha (RatInterval.point (s i))) with
    | none => simp [hm] at h
    | some masses =>
      simp [hm] at h
      rw [← h]
      have hmass (i : Fin d) : Contains (masses i).real (softAbs (alpha : ℝ) (sR i)) :=
        softAbs_coarse_box_sound alpha _ _ _ (rat_point_sound (s i)) ((HMC.gather_options_some _ masses).mp hm i)
      have hU : matContains (pointMatrix U) B.U := by rw [hB]; exact fun i j => rat_point_sound (U i j)
      have hUT : matContains (pointMatrix U.transpose) B.U.transpose := fun i j => hU j i
      have hm0 := box_mat_mul_sound p _ _ _ _ (box_mat_mul_sound p _ _ _ _ hU (diagonal_boxes_sound masses _ hmass)) hUT
      intro i j
      apply inflate_sound _ _ _ _ (hm0 i j)
      have he := spectral_function_witness (softAbs (alpha : ℝ)) hH0 B sR rfl
      change |spectralFunction (softAbs (alpha : ℝ)) X i j-spectralCompose B.U (softAbs (alpha : ℝ) ∘ sR) i j| ≤ (((d : ℚ)^4*delta : ℚ) : ℝ)
      rw [← he]
      push_cast
      exact hback i j
  next => simp at h

end AxiomInfer.RMHMC

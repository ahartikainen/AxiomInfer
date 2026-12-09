import AxiomInfer.MCMC.RMHMC.SpectralDifferentiability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise

theorem softabs_deriv_odd (alpha x : ℝ) (ha : 0 < alpha) :
    deriv (softAbs alpha) (-x) = -deriv (softAbs alpha) x := by
  have h := (softAbs_differentiable alpha ha (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)
  have he : (fun y : ℝ => softAbs alpha (-y)) = softAbs alpha := funext (softAbs_even ha)
  have h' : HasDerivAt (softAbs alpha) (-deriv (softAbs alpha) (-x)) x := by
    simpa [Function.comp_def,he] using h
  have hh := (softAbs_differentiable alpha ha x).hasDerivAt.unique h'
  linarith

theorem softabs_positive_deriv_bounds (alpha x : ℝ) (ha : 0 < alpha) (hx : 0 < x) :
    0 ≤ deriv (softAbs alpha) x ∧ deriv (softAbs alpha) x ≤ 1 := by
  let y := 2*alpha*x
  let e := Real.exp y
  have hy : 0 < y := by dsimp [y]; positivity
  have he : 0 < e := Real.exp_pos _
  have he1 : 1 < e := Real.one_lt_exp_iff.mpr hy
  have hden : 0 < (e-1)^2 := sq_pos_of_pos (sub_pos.mpr he1)
  have hs : y ≤ Real.sinh y := Real.self_le_sinh_iff.mpr hy.le
  rw [Real.sinh_eq,Real.exp_neg] at hs
  change y ≤ (e-e⁻¹)/2 at hs
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*e by positivity)
  have heq : (e-e⁻¹)/2*(2*e) = e^2-1 := by field_simp [he.ne'] <;> ring
  rw [heq] at hh
  have hn := Real.add_one_le_exp (-y)
  rw [Real.exp_neg] at hn
  change -y+1 ≤ e⁻¹ at hn
  have hh2 := mul_le_mul_of_nonneg_right hn he.le
  rw [inv_mul_cancel₀ he.ne'] at hh2
  have hform : deriv (softAbs alpha) x = (e^2-1-2*y*e)/(e-1)^2 := by
    rw [softAbs_deriv_nonzero ha hx.ne',softAbsSlope]
    change (e+1)/(e-1)-4*alpha*x*e/(e-1)^2 = _
    have he' : e-1 ≠ 0 := (sub_pos.mpr he1).ne'
    field_simp [he']
    dsimp [y]
    ring
  rw [hform]
  constructor
  · apply div_nonneg _ hden.le
    nlinarith only [hh]
  · apply (div_le_iff₀ hden).2
    nlinarith only [hh2]

theorem softabs_deriv_abs_le_one (alpha x : ℝ) (ha : 0 < alpha) : |deriv (softAbs alpha) x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hb := softabs_positive_deriv_bounds alpha (-x) ha (neg_pos.mpr hx)
    rw [softabs_deriv_odd alpha x ha] at hb
    exact abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩
  · subst x; rw [(softAbs_deriv_zero alpha ha).deriv,abs_zero]; norm_num
  · have hb := softabs_positive_deriv_bounds alpha x ha hx
    exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩

theorem softabs_lipschitz (alpha x y : ℝ) (ha : 0 < alpha) : |softAbs alpha y-softAbs alpha x| ≤ |y-x| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => softAbs_differentiable alpha ha z) (fun z _ => by simpa [Real.norm_eq_abs] using softabs_deriv_abs_le_one alpha z ha)
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h

theorem softabs_dd_abs_le_one (alpha x y : ℝ) (ha : 0 < alpha) : |scalarDivDiff (softAbs alpha) x y| ≤ 1 := by
  by_cases he : x = y
  · subst y; simpa [scalarDivDiff] using softabs_deriv_abs_le_one alpha x ha
  · rw [scalarDivDiff,if_neg he,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))).2 (by simpa using softabs_lipschitz alpha x y ha)

/-- A bound for the spectral metric's sensitivity to a symmetric
backward error. The conservative dimension factor is for the elementwise
max norm, not the spectral/operator norm. -/
theorem softabs_matrix_lipschitz {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (A X : DenseMat d) (hA : A.IsHermitian) (hX : X.IsHermitian) :
    ‖spectralFunction (softAbs alpha) X-spectralFunction (softAbs alpha) A‖ ≤ (d : ℝ)^4*‖X-A‖ := by
  let B := hermitianBasis hA
  let C := hermitianBasis hX
  let s := hA.eigenvalues
  let t := hX.eigenvalues
  let R := spectralFunction (softAbs alpha) X-spectralFunction (softAbs alpha) A
  have hs : A = spectralCompose B.U s := hermitian_spectral_witness hA
  have ht : X = spectralCompose C.U t := hermitian_spectral_witness hX
  have hm := mixed_norm_bound B C (X-A)
  have hb : ‖B.U.transpose*R*C.U‖ ≤ (d : ℝ)^2*‖X-A‖ := by
    apply (Matrix.norm_le_iff (by positivity)).2
    intro i j
    rw [Real.norm_eq_abs]
    dsimp [R]
    rw [spectral_function_witness _ hX C t ht,spectral_function_witness _ hA B s hs,spectral_increment,← hs,← ht,abs_mul]
    have hdd := softabs_dd_abs_le_one alpha (s i) (t j) ha
    have he := (Matrix.norm_apply_le_norm (B.U.transpose*(X-A)*C.U) (i := i) (j := j)).trans hm
    rw [Real.norm_eq_abs] at he
    simpa using mul_le_mul hdd he (abs_nonneg _) zero_le_one
  calc
    ‖R‖ ≤ (d : ℝ)^2*‖B.U.transpose*R*C.U‖ := mixed_norm_recover B C R
    _ ≤ (d : ℝ)^2*((d : ℝ)^2*‖X-A‖) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- A numerical matrix multiplication with explicit outward rounding. -/
abbrev BoxMat (d : Nat) := Fin d → Fin d → RatInterval

def boxMatMul {d : Nat} (p : Nat) (A B : BoxMat d) : BoxMat d :=
  fun i j => vectorDot p (A i) (fun k => B k j)

def matContains {d : Nat} (a : BoxMat d) (A : DenseMat d) : Prop := ∀ i j, Contains (a i j).real (A i j)

theorem box_mat_mul_sound {d : Nat} (p : Nat) (a b : BoxMat d) (A B : DenseMat d)
    (ha : matContains a A) (hb : matContains b B) : matContains (boxMatMul p a b) (A*B) := by
  intro i j
  change Contains (vectorDot p (a i) (fun k => b k j)).real (∑ k, A i k*B k j)
  exact vector_dot_sound p _ _ _ _ (ha i) (fun k => hb k j)

/-- Apply the genuine dense spectral differential using supplied
certified coefficient intervals. A repeated eigenvalue's coefficient
must enclose the scalar derivative, not a division by an uncertain gap. -/
def boxSpectralDifferential {d : Nat} (p : Nat) (basis coeff E : BoxMat d) : BoxMat d :=
  let rot := boxMatMul p (boxMatMul p (fun i j => basis j i) E) basis
  let weighted : BoxMat d := fun i j => (coeff i j).mul (rot i j)
  boxMatMul p (boxMatMul p basis weighted) (fun i j => basis j i)

theorem box_spectral_differential_sound {d : Nat} (p : Nat) (basis coeff e : BoxMat d)
    (B : OrthogonalBasis d) (s : Vec d) (f : ℝ → ℝ) (E : DenseMat d)
    (hb : matContains basis B.U) (he : matContains e E)
    (hc : ∀ i j, Contains (coeff i j).real (scalarDivDiff f (s i) (s j))) :
    matContains (boxSpectralDifferential p basis coeff e) (spectralDifferential B s f E) := by
  have hbt : matContains (fun i j => basis j i) B.U.transpose := fun i j => hb j i
  have hrot := box_mat_mul_sound p _ _ _ _ (box_mat_mul_sound p _ _ _ _ hbt he) hb
  have hw : matContains (fun i j => (coeff i j).mul (boxMatMul p (boxMatMul p (fun i j => basis j i) e) basis i j))
      (Matrix.of fun i j => scalarDivDiff f (s i) (s j)*(B.U.transpose*E*B.U) i j) := by
    intro i j
    exact rat_mul_sound _ _ _ _ (hc i j) (hrot i j)
  rw [spectral_diff_apply]
  exact box_mat_mul_sound p _ _ _ _ (box_mat_mul_sound p _ _ _ _ hb hw) hbt

/-- For every pair of exact real eigenvalues a coarse but cancellation-
free coefficient interval. A refined oracle may narrow this enclosure. -/
def coarseSoftAbsDD : RatInterval := ⟨-1,1,by norm_num⟩

theorem coarse_softabs_dd_sound (alpha x y : ℝ) (ha : 0 < alpha) :
    Contains coarseSoftAbsDD.real (scalarDivDiff (softAbs alpha) x y) := by
  have h := abs_le.mp (softabs_dd_abs_le_one alpha x y ha)
  simpa [coarseSoftAbsDD,RatInterval.real,Contains] using h

/-- The entrywise residual of an exact orthogonal approximate spectral
matrix bounds the true metric error. No matching of eigenvector columns
of the true Hessian is needed. -/
theorem softabs_backward_error {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (A A0 : DenseMat d) (hA : A.IsHermitian) (hA0 : A0.IsHermitian) (delta : ℝ) (hd : 0 ≤ delta)
    (herr : ∀ i j, |A i j-A0 i j| ≤ delta) :
    ∀ i j, |spectralFunction (softAbs alpha) A i j-spectralFunction (softAbs alpha) A0 i j| ≤ (d : ℝ)^4*delta := by
  have hn : ‖A-A0‖ ≤ delta := (Matrix.norm_le_iff hd).2 (fun i j => by simpa [Real.norm_eq_abs] using herr i j)
  intro i j
  have he := (Matrix.norm_apply_le_norm (spectralFunction (softAbs alpha) A-spectralFunction (softAbs alpha) A0) (i := i) (j := j)).trans
    (softabs_matrix_lipschitz alpha ha A0 A hA0 hA)
  exact (by simpa [Real.norm_eq_abs] using he : |spectralFunction (softAbs alpha) A i j-spectralFunction (softAbs alpha) A0 i j| ≤ (d : ℝ)^4*‖A-A0‖).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

end AxiomInfer.RMHMC

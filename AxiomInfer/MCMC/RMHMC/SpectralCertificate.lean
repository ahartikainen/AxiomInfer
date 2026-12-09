import AxiomInfer.MCMC.RMHMC.DenseSpectral
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open scoped BigOperators

/-- Mixed eigenbases, rather than a differentiable choice of eigenvectors.
This identity is valid even when the two matrices have repeated eigenvalues. -/
theorem spectral_mixed_left {d : Nat} (B C : OrthogonalBasis d) (s : Vec d) :
    B.U.transpose * spectralCompose B.U s * C.U = Matrix.diagonal s * (B.U.transpose * C.U) := by
  unfold spectralCompose
  calc
    _ = (B.U.transpose * B.U) * Matrix.diagonal s * (B.U.transpose * C.U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [B.left, Matrix.one_mul]

theorem spectral_mixed_right {d : Nat} (B C : OrthogonalBasis d) (s : Vec d) :
    B.U.transpose * spectralCompose C.U s * C.U = (B.U.transpose * C.U) * Matrix.diagonal s := by
  unfold spectralCompose
  calc
    _ = (B.U.transpose * C.U) * Matrix.diagonal s * (C.U.transpose * C.U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [C.left, Matrix.mul_one]

theorem spectral_mixed_difference {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d) (i j : Fin d) :
    (B.U.transpose * (spectralCompose C.U t - spectralCompose B.U s) * C.U) i j =
      (t j-s i)*(B.U.transpose*C.U) i j := by
  rw [Matrix.mul_sub, Matrix.sub_mul, spectral_mixed_right, spectral_mixed_left]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

noncomputable def scalarDivDiff (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv f x else (f y-f x)/(y-x)

theorem scalar_divdiff_mul (f : ℝ → ℝ) (x y : ℝ) :
    scalarDivDiff f x y * (y-x) = f y-f x := by
  by_cases h : x = y
  · subst y; simp [scalarDivDiff]
  · rw [scalarDivDiff,if_neg h]
    field_simp [sub_ne_zero.mpr (Ne.symm h)]

/-- Exact two-matrix increment formula (not a derivative assumption).
The diagonal case never divides by a vanishing spectral gap. -/
theorem spectral_increment {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d)
    (f : ℝ → ℝ) (i j : Fin d) :
    (B.U.transpose * (spectralCompose C.U (f ∘ t) - spectralCompose B.U (f ∘ s)) * C.U) i j =
      scalarDivDiff f (s i) (t j) *
      (B.U.transpose * (spectralCompose C.U t - spectralCompose B.U s) * C.U) i j := by
  rw [spectral_mixed_difference, spectral_mixed_difference]
  simp only [Function.comp_apply]
  rw [← mul_assoc,scalar_divdiff_mul]

theorem mixed_zero_reflects {d : Nat} (B C : OrthogonalBasis d) (A : DenseMat d)
    (h : B.U.transpose * A * C.U = 0) : A = 0 := by
  calc
    A = B.U * (B.U.transpose * A * C.U) * C.U.transpose := by
      symm
      calc
        _ = (B.U * B.U.transpose) * A * (C.U * C.U.transpose) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [B.right,C.right,Matrix.one_mul,Matrix.mul_one]
    _ = 0 := by rw [h,Matrix.mul_zero,Matrix.zero_mul]

/-- Functional calculus is independent of basis, permutations and
rotations inside repeated eigenspaces. No eigenvector smoothness used. -/
theorem spectral_function_basis_independent {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d)
    (f : ℝ → ℝ) (h : spectralCompose B.U s = spectralCompose C.U t) :
    spectralCompose B.U (f ∘ s) = spectralCompose C.U (f ∘ t) := by
  have hz : B.U.transpose * (spectralCompose C.U (f ∘ t) - spectralCompose B.U (f ∘ s)) * C.U = 0 := by
    ext i j
    rw [spectral_increment, h,sub_self, Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,mul_zero]
  exact (sub_eq_zero.mp (mixed_zero_reflects B C _ hz)).symm

theorem softabs_basis_independent {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d) (alpha : ℝ)
    (h : spectralCompose B.U s = spectralCompose C.U t) :
    spectralCompose B.U (softAbs alpha ∘ s) = spectralCompose C.U (softAbs alpha ∘ t) :=
  spectral_function_basis_independent B C s t _ h

/-- An executable exact-rational spectral witness validator. It is not a
floating-point eigensolver: approximate orthogonality cannot pass. -/
abbrev RatMat (d : Nat) := Matrix (Fin d) (Fin d) ℚ

def rationalSpectralCheck {d : Nat} (A U : RatMat d) (s : Fin d → ℚ) : Bool :=
  decide (U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ A = U * Matrix.diagonal s * U.transpose)

def castMat {d : Nat} (A : RatMat d) : DenseMat d := A.map (fun x => (x : ℝ))

theorem cast_mat_mul {d : Nat} (A B : RatMat d) : castMat (A*B) = castMat A * castMat B := by
  ext i j
  simp [castMat,Matrix.mul_apply,Matrix.map_apply,Rat.cast_sum]

theorem cast_mat_transpose {d : Nat} (A : RatMat d) : castMat A.transpose = (castMat A).transpose := rfl

theorem cast_mat_one (d : Nat) : castMat (1 : RatMat d) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [castMat,Matrix.one_apply,h]

theorem cast_mat_diagonal {d : Nat} (s : Fin d → ℚ) :
    castMat (Matrix.diagonal s) = Matrix.diagonal (fun i => (s i : ℝ)) := by
  ext i j
  by_cases h : i = j <;> simp [castMat,Matrix.diagonal_apply,h]

theorem rational_spectral_check_sound {d : Nat} (A U : RatMat d) (s : Fin d → ℚ)
    (h : rationalSpectralCheck A U s = true) :
    ∃ B : OrthogonalBasis d, B.U = castMat U ∧ castMat A = spectralCompose B.U (fun i => (s i : ℝ)) := by
  have hh : U.transpose*U = 1 ∧ U*U.transpose = 1 ∧ A = U*Matrix.diagonal s*U.transpose := of_decide_eq_true h
  have hl := congrArg castMat hh.1
  have hr := congrArg castMat hh.2.1
  rw [cast_mat_mul,cast_mat_transpose,cast_mat_one] at hl hr
  refine ⟨⟨castMat U,hl,hr⟩,rfl,?_⟩
  rw [hh.2.2,cast_mat_mul,cast_mat_mul,cast_mat_diagonal,cast_mat_transpose]
  rfl

end AxiomInfer.RMHMC

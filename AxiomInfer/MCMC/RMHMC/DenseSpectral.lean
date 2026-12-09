import AxiomInfer.MCMC.RMHMC.SoftAbsBox
import AxiomInfer.MCMC.RMHMC.SoftAbsSmooth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.Numerics AxiomInfer.HMC
open scoped BigOperators

abbrev DenseMat (d : Nat) := Matrix (Fin d) (Fin d) ℝ

/-- The basis is an exact orthogonal spectral witness for a symmetric
Hessian; its numerical certification is a separate obligation. -/
structure OrthogonalBasis (d : Nat) where
  U : DenseMat d
  left : U.transpose * U = 1
  right : U * U.transpose = 1

noncomputable def spectralCompose {d : Nat} (U : DenseMat d) (s : Vec d) : DenseMat d :=
  U * Matrix.diagonal s * U.transpose

theorem spectral_inverse_product {d : Nat} (B : OrthogonalBasis d) (s : Vec d) (hs : ∀ i, s i ≠ 0) :
    spectralCompose B.U s * spectralCompose B.U (fun i => (s i)⁻¹) = 1 := by
  have hd : Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have he : (fun i => s i * (s i)⁻¹) = (fun _ : Fin d => (1 : ℝ)) := funext (fun i => mul_inv_cancel₀ (hs i))
    rw [he, Matrix.diagonal_one]
  unfold spectralCompose
  calc
    B.U * Matrix.diagonal s * B.U.transpose * (B.U * Matrix.diagonal (fun i => (s i)⁻¹) * B.U.transpose) =
        B.U * Matrix.diagonal s * (B.U.transpose * B.U) * Matrix.diagonal (fun i => (s i)⁻¹) * B.U.transpose := by simp only [Matrix.mul_assoc]
    _ = B.U * (Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹)) * B.U.transpose := by rw [B.left,Matrix.mul_one,Matrix.mul_assoc B.U]
    _ = 1 := by rw [hd,Matrix.mul_one,B.right]

theorem spectral_det {d : Nat} (B : OrthogonalBasis d) (s : Vec d) :
    (spectralCompose B.U s).det = ∏ i,s i := by
  have h := congrArg Matrix.det B.right
  rw [Matrix.det_mul,Matrix.det_one] at h
  unfold spectralCompose
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc
    B.U.det * (∏ i,s i) * B.U.transpose.det = (B.U.det * B.U.transpose.det) * (∏ i,s i) := by ring
    _ = _ := by rw [h,one_mul]

noncomputable def spectralSolve {d : Nat} (U : DenseMat d) (s p : Vec d) : Vec d :=
  U.mulVec (fun i => (U.transpose.mulVec p) i / s i)

theorem spectral_solve_matrix {d : Nat} (U : DenseMat d) (s p : Vec d) :
    spectralSolve U s p = (spectralCompose U (fun i => (s i)⁻¹)).mulVec p := by
  unfold spectralSolve spectralCompose
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  congr 1
  funext i
  rw [Matrix.mulVec_diagonal,div_eq_mul_inv,mul_comm]

theorem spectral_solve_exact {d : Nat} (B : OrthogonalBasis d) (s p : Vec d) (hs : ∀ i, s i ≠ 0) :
    (spectralCompose B.U s).mulVec (spectralSolve B.U s p) = p := by
  rw [spectral_solve_matrix,Matrix.mulVec_mulVec,spectral_inverse_product B s hs,Matrix.one_mulVec]

/-- The divided-difference diagonal uses the actual derivative, including
repeated and zero eigenvalues. No division by an eigenvalue gap is made
at equality. -/
noncomputable def softAbsDividedDifference (alpha x y : ℝ) : ℝ :=
  if x = y then deriv (softAbs alpha) x else (softAbs alpha y-softAbs alpha x)/(y-x)

theorem softabs_divdiff_symmetric (alpha x y : ℝ) :
    softAbsDividedDifference alpha x y = softAbsDividedDifference alpha y x := by
  by_cases h : x = y
  · subst y; simp [softAbsDividedDifference]
  · unfold softAbsDividedDifference
    rw [if_neg h,if_neg (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)] <;> ring

theorem softabs_divdiff_zero (alpha : ℝ) (ha : 0 < alpha) : softAbsDividedDifference alpha 0 0 = 0 := by
  simp [softAbsDividedDifference,(softAbs_deriv_zero alpha ha).deriv]

/-- Algebraic spectral tangent identity. For a differentiable orthogonal
spectral path, `basisRate` is U^T U', and the rotated Hessian tangent is
lambdaRate on the diagonal plus the commutator with diag(lambda).
The analogous rotated metric tangent is precisely the divided difference
of SoftAbs times that Hessian tangent. This does NOT assume or prove
existence of a differentiable eigenbasis at every repeated eigenvalue. -/
theorem spectral_tangent_entry {d : Nat} (alpha : ℝ) (lambda dlambda : Vec d)
    (basisRate : DenseMat d) (i j : Fin d) :
    (if i = j then deriv (softAbs alpha) (lambda i) * dlambda i else 0) +
      basisRate i j * (softAbs alpha (lambda j)-softAbs alpha (lambda i)) =
    softAbsDividedDifference alpha (lambda i) (lambda j) *
      ((if i = j then dlambda i else 0) + basisRate i j * (lambda j-lambda i)) := by
  by_cases hij : i = j
  · subst j; simp [softAbsDividedDifference]
  · simp only [hij,if_false,zero_add]
    by_cases h : lambda i = lambda j
    · rw [h]; simp [softAbsDividedDifference]
    · rw [softAbsDividedDifference,if_neg h]
      field_simp [sub_ne_zero.mpr (Ne.symm h)] <;> ring

/-- Dense spectral projection, scaling by positive SoftAbs eigenvalues,
and reconstruction, with the log determinant from the same enclosures. -/
def denseMetricBox {d : Nat} (p terms parts fuel : Nat) (alpha : ℚ)
    (basis : Fin d → Fin d → RatInterval) (lambda momentum : BoxVec d) : Option (BoxVec d × RatInterval) := do
  let projected := matrixVector p (fun i j => basis j i) momentum
  let (scaled,logDet) ← diagonalMetricBox p terms parts fuel alpha lambda projected
  return (matrixVector p basis scaled,logDet)

theorem dense_metric_box_sound {d : Nat} (p terms parts fuel : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (basis : Fin d → Fin d → RatInterval) (lambda momentum : BoxVec d) (B : OrthogonalBasis d) (l r : Vec d)
    (hB : ∀ i j, Contains (basis i j).real (B.U i j)) (hl : boxContains lambda l) (hr : boxContains momentum r)
    (out : BoxVec d × RatInterval) (ho : denseMetricBox p terms parts fuel alpha basis lambda momentum = some out) :
    (∀ i, Contains (out.1 i).real (spectralSolve B.U (fun j => softAbs (alpha : ℝ) (l j)) r i)) ∧
      Contains out.2.real (Real.log (spectralCompose B.U (fun j => softAbs (alpha : ℝ) (l j))).det) := by
  unfold denseMetricBox at ho
  let projected := matrixVector p (fun i j => basis j i) momentum
  have hproj : boxContains projected (B.U.transpose.mulVec r) :=
    matrix_vector_sound p _ _ _ _ (fun i j => hB j i) hr
  cases hstep : diagonalMetricBox p terms parts fuel alpha lambda projected with
  | none => simp [projected] at hstep; simp [hstep] at ho
  | some res =>
    change ((diagonalMetricBox p terms parts fuel alpha lambda projected).bind fun s => some (matrixVector p basis s.1,s.2)) = some out at ho
    rw [hstep] at ho
    simp at ho
    rw [← ho]
    have h := diagonal_metric_box_sound p terms parts fuel alpha ha lambda projected l (B.U.transpose.mulVec r) hl hproj res hstep
    constructor
    · exact matrix_vector_sound p _ _ _ _ hB h.1
    · rw [spectral_det,Real.log_prod (fun j _ => (softAbs_positive (by exact_mod_cast ha : (0 : ℝ) < alpha) (l j)).ne')]
      exact h.2

end AxiomInfer.RMHMC

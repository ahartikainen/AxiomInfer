import AxiomInfer.MCMC.RMHMC.SpectralCertificate
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open scoped BigOperators Matrix.Norms.Elementwise
open Filter Asymptotics

/-- The orthogonal change of basis is bounded in the entrywise max norm. -/
theorem orthogonal_entry_abs {d : Nat} (B : OrthogonalBasis d) (i j : Fin d) : |B.U i j| ≤ 1 := by
  have h := congrArg (fun A : DenseMat d => A j j) B.left
  change (B.U.transpose*B.U) j j = (1 : DenseMat d) j j at h
  simp [Matrix.mul_apply, Matrix.one_apply] at h
  have hs : B.U i j * B.U i j ≤ ∑ k, B.U k j * B.U k j :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (B.U k j)) (Finset.mem_univ i)
  rw [h] at hs
  rw [abs_le]
  constructor <;> nlinarith

theorem mat_mul_abs_bound {d : Nat} (A B : DenseMat d) (a b : ℝ)
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (i j : Fin d) : |(A*B) i j| ≤ (d : ℝ)*a*b := by
  rw [Matrix.mul_apply]
  calc
    |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, a*b := Finset.sum_le_sum (fun k _ => by rw [abs_mul]; exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ha0)
    _ = _ := by simp; ring

theorem mixed_norm_bound {d : Nat} (B C : OrthogonalBasis d) (A : DenseMat d) :
    ‖B.U.transpose * A * C.U‖ ≤ (d : ℝ)^2*‖A‖ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  rw [Real.norm_eq_abs]
  have hA (k l : Fin d) : |A k l| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm A (i := k) (j := l))
  have h1 (k l : Fin d) : |(B.U.transpose*A) k l| ≤ (d : ℝ)*‖A‖ := by
    simpa using mat_mul_abs_bound B.U.transpose A 1 ‖A‖ (fun k l => orthogonal_entry_abs B l k) hA zero_le_one (norm_nonneg _) k l
  have h2 := mat_mul_abs_bound (B.U.transpose*A) C.U ((d : ℝ)*‖A‖) 1 h1 (orthogonal_entry_abs C) (by positivity) zero_le_one i j
  convert h2 using 1 <;> ring

noncomputable def transposeBasis {d : Nat} (B : OrthogonalBasis d) : OrthogonalBasis d :=
  ⟨B.U.transpose,by simpa using B.right,by simpa using B.left⟩

theorem mixed_recover {d : Nat} (B C : OrthogonalBasis d) (A : DenseMat d) :
    B.U * (B.U.transpose*A*C.U) * C.U.transpose = A := by
  calc
    _ = (B.U*B.U.transpose)*A*(C.U*C.U.transpose) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [B.right,C.right,Matrix.one_mul,Matrix.mul_one]

theorem mixed_norm_recover {d : Nat} (B C : OrthogonalBasis d) (A : DenseMat d) :
    ‖A‖ ≤ (d : ℝ)^2*‖B.U.transpose*A*C.U‖ := by
  have h := mixed_norm_bound (transposeBasis B) (transposeBasis C) (B.U.transpose*A*C.U)
  simpa [transposeBasis,mixed_recover] using h

noncomputable def changeBasis {d : Nat} (B C : OrthogonalBasis d) : OrthogonalBasis d where
  U := B.U.transpose*C.U
  left := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = C.U.transpose*(B.U*B.U.transpose)*C.U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [B.right,Matrix.mul_one,C.left]
  right := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = B.U.transpose*(C.U*C.U.transpose)*B.U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.right,Matrix.mul_one,B.left]

/-- Spectral values are bounded without ordering eigenvectors. -/
theorem spectral_value_bound {d : Nat} (B : OrthogonalBasis d) (s : Vec d) (j : Fin d) :
    |s j| ≤ (d : ℝ)^2*‖spectralCompose B.U s‖ := by
  have h := mixed_norm_bound B B (spectralCompose B.U s)
  rw [spectral_mixed_left,B.left,Matrix.mul_one] at h
  have h' := Matrix.norm_apply_le_norm (Matrix.diagonal s) (i := j) (j := j)
  simpa [Real.norm_eq_abs] using h'.trans h

/-- The spectral derivative candidate is linear in the actual matrix
increment. Repeated eigenvalues use the scalar derivative. -/
noncomputable def spectralDifferential {d : Nat} (B : OrthogonalBasis d) (s : Vec d) (f : ℝ → ℝ) :
    DenseMat d →L[ℝ] DenseMat d :=
  ({ toFun := fun E => B.U * (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*E*B.U) i j) * B.U.transpose
     map_add' := by
       intro X Y
       have h : (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*(X+Y)*B.U) i j) =
           (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*X*B.U) i j) +
           (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*Y*B.U) i j) := by
         ext i j; simp [Matrix.mul_add,Matrix.add_mul,mul_add]
       rw [h,Matrix.mul_add,Matrix.add_mul]
     map_smul' := by
       intro r X
       have h : (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*(r • X)*B.U) i j) =
           r • (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*X*B.U) i j) := by
         ext i j; simp [Matrix.mul_smul,Matrix.smul_mul]; ring
       rw [h,Matrix.mul_smul,Matrix.smul_mul]
       rfl } : DenseMat d →ₗ[ℝ] DenseMat d).toContinuousLinearMap

theorem spectral_diff_apply {d : Nat} (B : OrthogonalBasis d) (s : Vec d) (f : ℝ → ℝ) (E : DenseMat d) :
    spectralDifferential B s f E = B.U * (Matrix.of fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*E*B.U) i j) * B.U.transpose := rfl

/-- The exact Frechet residual in mixed coordinates, including when
one or both eigensystems have repeated eigenvalues. -/
theorem spectral_remainder_entry {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d) (f : ℝ → ℝ)
    (i j : Fin d) :
    let E := spectralCompose C.U t - spectralCompose B.U s
    let R := spectralCompose C.U (f ∘ t) - spectralCompose B.U (f ∘ s) - spectralDifferential B s f E
    (B.U.transpose*R*C.U) i j = ∑ k, (scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k)) *
      (B.U.transpose*E*B.U) i k * (B.U.transpose*C.U) k j := by
  dsimp only
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,spectral_increment,spectral_diff_apply]
  let E := spectralCompose C.U t - spectralCompose B.U s
  let D : DenseMat d := fun i j => scalarDivDiff f (s i) (s j) * (B.U.transpose*E*B.U) i j
  have hD : B.U.transpose*(B.U*D*B.U.transpose)*C.U = D*(B.U.transpose*C.U) := by
    calc
      _ = (B.U.transpose*B.U)*D*(B.U.transpose*C.U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [B.left,Matrix.one_mul]
  have hE : B.U.transpose*E*C.U = (B.U.transpose*E*B.U)*(B.U.transpose*C.U) := by
    symm
    calc
      _ = B.U.transpose*E*(B.U*B.U.transpose)*C.U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [B.right,Matrix.mul_one]
  change scalarDivDiff f (s i) (t j) * (B.U.transpose*E*C.U) i j - (B.U.transpose*(B.U*D*B.U.transpose)*C.U) i j = _
  rw [hD,hE,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [D]
  ring

/-- Finite spectral increment error: if divided differences vary by at
most eta near each fixed eigenvalue, and are bounded by M on the relevant
spectrum, use the spectral-overlap equation to control far pairs.
No differentiable eigenbasis or eigenvalue-gap lower bound is required. -/
theorem spectral_remainder_bound {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d) (f : ℝ → ℝ)
    (eta delta M : ℝ) (heta : 0 ≤ eta) (hd : 0 < delta) (hM : 0 ≤ M)
    (hnear : ∀ i k j, |t j-s k| < delta → |scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k)| ≤ eta)
    (hfar : ∀ i k j, |scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k)| ≤ M)
    (hsmall : M*((d : ℝ)^2*‖spectralCompose C.U t-spectralCompose B.U s‖) ≤ eta*delta) :
    ‖spectralCompose C.U (f ∘ t)-spectralCompose B.U (f ∘ s)-
      spectralDifferential B s f (spectralCompose C.U t-spectralCompose B.U s)‖ ≤
      (d : ℝ)^5*eta*‖spectralCompose C.U t-spectralCompose B.U s‖ := by
  let E := spectralCompose C.U t-spectralCompose B.U s
  let R := spectralCompose C.U (f ∘ t)-spectralCompose B.U (f ∘ s)-spectralDifferential B s f E
  have hD := mixed_norm_bound B B E
  have hC := mixed_norm_bound B C E
  have hterm (i k j : Fin d) :
      |(scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k))*(B.U.transpose*C.U) k j| ≤ eta := by
    rw [abs_mul]
    by_cases h : |t j-s k| < delta
    · have h' := orthogonal_entry_abs (changeBasis B C) k j
      change |(B.U.transpose*C.U) k j| ≤ 1 at h'
      calc
        _ ≤ eta*1 := mul_le_mul (hnear i k j h) h' (abs_nonneg _) heta
        _ = _ := mul_one _
    · have hh : delta ≤ |t j-s k| := le_of_not_gt h
      have hentry := Matrix.norm_apply_le_norm (B.U.transpose*E*C.U) (i := k) (j := j)
      rw [Real.norm_eq_abs] at hentry
      have hprod := hentry.trans hC
      dsimp [E] at hprod
      rw [spectral_mixed_difference,abs_mul] at hprod
      apply (le_of_mul_le_mul_right ?_ hd)
      calc
        _ = (|scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k)| * delta) * |(B.U.transpose*C.U) k j| := by ring
        _ ≤ (M * |t j-s k|) * |(B.U.transpose*C.U) k j| := by gcongr; exact hfar i k j
        _ = M*(|t j-s k| * |(B.U.transpose*C.U) k j|) := by ring
        _ ≤ M*((d : ℝ)^2*‖E‖) := mul_le_mul_of_nonneg_left hprod hM
        _ ≤ eta*delta := hsmall
  have hbound : ‖B.U.transpose*R*C.U‖ ≤ (d : ℝ)^3*eta*‖E‖ := by
    apply (Matrix.norm_le_iff (by positivity)).2
    intro i j
    rw [Real.norm_eq_abs]
    dsimp [R,E]
    rw [spectral_remainder_entry]
    calc
      _ ≤ ∑ k : Fin d, |(scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k)) *
          (B.U.transpose*E*B.U) i k * (B.U.transpose*C.U) k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, eta*((d : ℝ)^2*‖E‖) := by
        apply Finset.sum_le_sum
        intro k _
        have hentry := (Matrix.norm_apply_le_norm (B.U.transpose*E*B.U) (i := i) (j := k)).trans hD
        rw [Real.norm_eq_abs] at hentry
        rw [show (scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k)) * (B.U.transpose*E*B.U) i k * (B.U.transpose*C.U) k j =
          ((scalarDivDiff f (s i) (t j)-scalarDivDiff f (s i) (s k))*(B.U.transpose*C.U) k j)*(B.U.transpose*E*B.U) i k by ring, abs_mul]
        exact mul_le_mul (hterm i k j) hentry (abs_nonneg _) heta
      _ = _ := by simp; ring
  calc
    ‖R‖ ≤ (d : ℝ)^2*‖B.U.transpose*R*C.U‖ := mixed_norm_recover B C R
    _ ≤ (d : ℝ)^2*((d : ℝ)^3*eta*‖E‖) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

end AxiomInfer.RMHMC

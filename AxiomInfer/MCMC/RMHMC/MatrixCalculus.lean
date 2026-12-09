import AxiomInfer.MCMC.RMHMC.DenseSpectral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace AxiomInfer.RMHMC
open scoped BigOperators Matrix.Norms.Elementwise Topology
open AxiomInfer.HMC

/-- The determinant's actual alternating row map, with continuity proved
from the matrix topology. No smooth eigenvector selection is used. -/
noncomputable def determinantCML {d : Nat} : ContinuousMultilinearMap ℝ (fun _ : Fin d => Vec d) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := (continuous_id : Continuous (fun A : DenseMat d => A)).matrix_det

/-- Entrywise path differentiation implies differentiation of the actual
multilinear determinant. This also applies to singular matrices. -/
theorem matrix_det_path_rows {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) :
    HasDerivAt (fun x => (G x).det) (∑ i, ((G t).updateRow i (D i)).det) t := by
  have hG : HasDerivAt G D t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hd := ((determinantCML (d := d)).hasFDerivAt (G t)).comp t hG.hasFDerivAt
  have hh := hd.hasDerivAt
  have hval : ((determinantCML (d := d)).linearDeriv (G t)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ D) 1 = ∑ i, ((G t).updateRow i (D i)).det := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one, ContinuousMultilinearMap.linearDeriv_apply]
    rfl
  exact hval ▸ hh

/-- Replacing a row by the corresponding row of D multiplies the
original determinant by the diagonal entry of D*G^{-1}. -/
theorem row_replacement_jacobi {d : Nat} (G D : DenseMat d) (h : G.det ≠ 0) (i : Fin d) :
    (G.updateRow i (D i)).det = (D * G⁻¹) i i * G.det := by
  have hU : IsUnit G.det := isUnit_iff_ne_zero.mpr h
  have he : D i = ∑ k, (D * G⁻¹) i k • G k := by
    funext j
    have hh := congrArg (fun M : DenseMat d => M i j) (Matrix.nonsing_inv_mul_cancel_right G D hU)
    simpa [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul] using hh.symm
  rw [he, Matrix.det_updateRow_sum, smul_eq_mul]

/-- Jacobi's formula in trace form, for any differentiable nonsingular
real matrix path. -/
theorem matrix_det_path_jacobi {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (hn : (G t).det ≠ 0) :
    HasDerivAt (fun x => (G x).det) ((G t).det * ∑ i, ((G t)⁻¹ * D) i i) t := by
  have hd := matrix_det_path_rows G D t h
  have he : (∑ i, ((G t).updateRow i (D i)).det) = (G t).det * ∑ i, ((G t)⁻¹ * D) i i := by
    have htrace : (∑ i, (D*(G t)⁻¹) i i) = ∑ i, ((G t)⁻¹*D) i i := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [row_replacement_jacobi _ _ hn, ← Finset.sum_mul, htrace, mul_comm ((G t).det)]
  rwa [he] at hd

/-- The true log determinant derivative used in RMHMC. -/
theorem matrix_logdet_path {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (hn : 0 < (G t).det) :
    HasDerivAt (fun x => Real.log (G x).det) (∑ i, ((G t)⁻¹ * D) i i) t := by
  have hd := (Real.hasDerivAt_log hn.ne').comp t (matrix_det_path_jacobi G D t h hn.ne')
  convert hd using 1
  · rfl
  · rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

/-- The adjugate entries are differentiable polynomials of the actual
matrix entries, including at a singular matrix. -/
theorem adjugate_path_differentiable {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (i j : Fin d) :
    DifferentiableAt ℝ (fun x => (G x).adjugate i j) t := by
  simp_rw [Matrix.adjugate_apply]
  apply (matrix_det_path_rows (fun x => (G x).updateRow j (Pi.single i 1))
    (D.updateRow j 0) t ?_).differentiableAt
  intro k l
  by_cases hk : k = j
  · subst k
    simpa [Matrix.updateRow_apply] using (hasDerivAt_const t ((Pi.single i (1:ℝ) : Fin d → ℝ) l))
  · simpa [Matrix.updateRow_apply,hk] using h k l

/-- Differentiability of the actual nonsingular inverse, not of a
separate inverse oracle. Follows from adjugate/determinant. -/
theorem inverse_entry_differentiable {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (hn : (G t).det ≠ 0) (i j : Fin d) :
    DifferentiableAt ℝ (fun x => (G x)⁻¹ i j) t := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((matrix_det_path_rows G D t h).differentiableAt.inv hn).mul (adjugate_path_differentiable G D t h i j)

/-- Differentiate the matrix identity G^-1 G = I in a neighborhood of
the nonsingular point. The derivative is uniquely -G^-1 D G^-1. -/
theorem matrix_inverse_path {d : Nat} (G : ℝ → DenseMat d) (D : DenseMat d) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun x => G x i j) (D i j) t) (hn : (G t).det ≠ 0) (i j : Fin d) :
    HasDerivAt (fun x => (G x)⁻¹ i j) ((-(G t)⁻¹ * D * (G t)⁻¹) i j) t := by
  let E : DenseMat d := fun i j => deriv (fun x => (G x)⁻¹ i j) t
  have hE (i j : Fin d) : HasDerivAt (fun x => (G x)⁻¹ i j) (E i j) t :=
    (inverse_entry_differentiable G D t h hn i j).hasDerivAt
  have hnear : ∀ᶠ x in 𝓝 t, (G x).det ≠ 0 :=
    (matrix_det_path_rows G D t h).continuousAt.eventually_ne hn
  have hz : E * G t + (G t)⁻¹ * D = 0 := by
    ext k l
    have hprod := HasDerivAt.fun_sum (u := Finset.univ) (fun a (_ : a ∈ Finset.univ) => (hE k a).mul (h a l))
    have hp : HasDerivAt (fun x => ((G x)⁻¹ * G x) k l) ((E * G t + (G t)⁻¹ * D) k l) t := by
      simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, add_comm, Pi.mul_apply] using hprod
    have heq : (fun x => ((G x)⁻¹ * G x) k l) =ᶠ[𝓝 t] fun _ => (1 : DenseMat d) k l := by
      filter_upwards [hnear] with x hx
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)]
    exact hp.unique ((hasDerivAt_const t ((1 : DenseMat d) k l)).congr_of_eventuallyEq heq)
  have hmul := congrArg (fun A : DenseMat d => A * (G t)⁻¹) hz
  have he : E = -((G t)⁻¹ * D * (G t)⁻¹) := by
    rw [Matrix.add_mul, Matrix.mul_assoc E, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.mul_one, Matrix.zero_mul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  simpa only [he, Matrix.neg_mul] using hE i j

end AxiomInfer.RMHMC

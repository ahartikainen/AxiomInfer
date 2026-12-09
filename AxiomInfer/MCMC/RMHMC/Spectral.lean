import AxiomInfer.MCMC.RMHMC.SoftAbs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

set_option autoImplicit false

namespace AxiomInfer.RMHMC

theorem softAbs_even {alpha : ℝ} (ha : 0 < alpha) (x : ℝ) :
    softAbs alpha (-x) = softAbs alpha x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [softAbs, if_neg (neg_ne_zero.mpr hx), softAbs, if_neg hx]
    have he : Real.exp (2*alpha*x) ≠ 1 := by
      intro h
      exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha.ne') hx) (by simpa only [Real.exp_eq_one_iff] using h)
    have harg : 2*alpha*(-x) = -(2*alpha*x) := by ring
    rw [harg, Real.exp_neg]
    have hn : Real.exp (2*alpha*x) ≠ 0 := Real.exp_ne_zero _
    have hden : (Real.exp (2*alpha*x))⁻¹ - 1 ≠ 0 := by
      intro h
      apply he
      have hh : (Real.exp (2*alpha*x))⁻¹ = 1 := sub_eq_zero.mp h
      have hm := congrArg (fun z : ℝ => z * Real.exp (2*alpha*x)) hh
      simp [hn] at hm
      exact hm.symm
    generalize ht : Real.exp (2*alpha*x) = t at *
    field_simp [hn, sub_ne_zero.mpr he, sub_ne_zero.mpr (Ne.symm he), hden]
    <;> ring

/-- Diagonal metric in an eigencoordinate system. -/
noncomputable def softAbsDiagonal {d : Nat} (alpha : ℝ) (eigenvalues : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => softAbs alpha (eigenvalues i))

theorem softAbs_diagonal_spd {d : Nat} {alpha : ℝ} (ha : 0 < alpha) (eigenvalues : Fin d → ℝ) :
    (softAbsDiagonal alpha eigenvalues).PosDef := by
  rw [softAbsDiagonal, Matrix.posDef_diagonal_iff]
  exact fun i => softAbs_positive ha (eigenvalues i)

/-- Congruence by a real eigenbasis; for an orthogonal eigenbasis U is a
unit, so this is the positive-definite spectral SoftAbs metric. -/
noncomputable def softAbsMetric {d : Nat} (alpha : ℝ) (eigenvalues : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U * softAbsDiagonal alpha eigenvalues * U.conjTranspose

theorem softAbs_metric_spd {d : Nat} {alpha : ℝ} (ha : 0 < alpha) (eigenvalues : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (hU : IsUnit U) :
    (softAbsMetric alpha eigenvalues U).PosDef := by
  unfold softAbsMetric
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mpr (softAbs_diagonal_spd ha eigenvalues)

theorem softAbs_metric_inverse_spd {d : Nat} {alpha : ℝ} (ha : 0 < alpha)
    (eigenvalues : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) (hU : IsUnit U) :
    (softAbsMetric alpha eigenvalues U)⁻¹.PosDef :=
  (softAbs_metric_spd ha eigenvalues U hU).inv

end AxiomInfer.RMHMC

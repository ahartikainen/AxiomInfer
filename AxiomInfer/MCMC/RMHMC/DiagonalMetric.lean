import AxiomInfer.MCMC.RMHMC.SoftAbsDerivative
import AxiomInfer.MCMC.RMHMC.Specification
import AxiomInfer.MCMC.HMC.Gaussian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- Diagonal SoftAbs geometry (exact when the Hessian is diagonal in the
 fixed coordinate basis). It must not be presented as the full dense
 SoftAbs metric for a general Hessian. -/
noncomputable def diagonalSoftAbsMass {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d) : DiagonalMass d where
  variance := fun i => ⟨softAbs alpha (lambda i), (softAbs_positive ha _).le⟩
  positive := fun i => softAbs_positive ha _

theorem diagonal_softabs_variance {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d) (i : Fin d) :
    ((diagonalSoftAbsMass alpha ha lambda).variance i : ℝ) = softAbs alpha (lambda i) :=
  rfl

/-- Solve and log determinant are derived from the same diagonal metric. -/
noncomputable def diagonalSoftAbsOps {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) : MetricOps d where
  solve q := diagonalVelocity (diagonalSoftAbsMass alpha ha (lambda q))
  logDet q := ∑ i,Real.log (softAbs alpha (lambda q i))

theorem diagonal_softabs_solve {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) (q p : Vec d) (i : Fin d) :
    (diagonalSoftAbsOps alpha ha lambda).solve q p i = p i / softAbs alpha (lambda q i) := by
  simp [diagonalSoftAbsOps,diagonalVelocity,diagonal_softabs_variance]

theorem diagonal_softabs_logdet {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) (q : Vec d) :
    (diagonalSoftAbsOps alpha ha lambda).logDet q = Real.log (softAbsDiagonal alpha (lambda q)).det := by
  rw [softAbsDiagonal, Matrix.det_diagonal, Real.log_prod (fun i _ => (softAbs_positive ha _).ne')]
  rfl

theorem diagonal_softabs_energy_even {d : Nat} (model : Model d) (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) (z : Phase (Vec d)) :
    energy model (diagonalSoftAbsOps alpha ha lambda) (flip z) = energy model (diagonalSoftAbsOps alpha ha lambda) z := by
  apply energy_flip
  intro q p
  exact diagonal_velocity_odd _ _

/-- Conditional momentum at each position has the normalized Gaussian
 product law, with precisely the metric used by solve. -/
theorem diagonal_softabs_momentum_probability {d : Nat} (alpha : ℝ) (ha : 0 < alpha) (lambda : Vec d → Vec d) (q : Vec d) :
    IsProbabilityMeasure (momentumLaw ((diagonalSoftAbsOps alpha ha lambda).solve q)
      (diagonalNormalizer (diagonalSoftAbsMass alpha ha (lambda q)))) :=
  diagonal_momentum_probability _

/-- Derivative of one kinetic-energy term in a position-dependent diagonal
 metric along a real coordinate path. The factor 1/2 and the log-det
 derivative are both included. -/
theorem diagonal_kinetic_hasDerivAt (m : ℝ → ℝ) (t dm p : ℝ) (hm : HasDerivAt m dm t) (hp : 0 < m t) :
    HasDerivAt (fun x => Real.log (m x)/2 + p^2/(2*m x))
      (dm/(2*m t)-p^2*dm/(2*(m t)^2)) t := by
  have hl := (hm.log hp.ne').div_const 2
  have hq := (hasDerivAt_const t (p^2)).div (hm.const_mul 2) (mul_ne_zero (by norm_num) hp.ne')
  convert hl.add hq using 1
  field_simp [hp.ne']
  <;> ring

end AxiomInfer.RMHMC

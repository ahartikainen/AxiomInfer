import AxiomInfer.MCMC.RMHMC.Spectral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open scoped Topology

/-- Scalar SoftAbs derivative away from the removable singularity.
 The zero extension and full spectral Frechet derivative (including
 repeated eigenvalues) require separate proofs. -/
noncomputable def softAbsSlope (alpha x : ℝ) : ℝ :=
  let e := Real.exp (2*alpha*x)
  (e+1)/(e-1) - 4*alpha*x*e/(e-1)^2

theorem softAbs_denominator_ne {alpha x : ℝ} (ha : 0 < alpha) (hx : x ≠ 0) :
    Real.exp (2*alpha*x)-1 ≠ 0 := by
  intro h
  have he : 2*alpha*x = 0 := by simpa only [Real.exp_eq_one_iff] using sub_eq_zero.mp h
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha.ne') hx) he

theorem softAbs_hasDerivAt_nonzero {alpha x : ℝ} (ha : 0 < alpha) (hx : x ≠ 0) :
    HasDerivAt (softAbs alpha) (softAbsSlope alpha x) x := by
  have hE : HasDerivAt (fun t : ℝ => Real.exp (2*alpha*t)) (Real.exp (2*alpha*x)*(2*alpha)) x :=
    (Real.hasDerivAt_exp (2*alpha*x)).comp x (hasDerivAt_const_mul (2*alpha))
  have hD := ((hasDerivAt_id x).mul (hE.add_const 1)).div (hE.sub_const 1) (softAbs_denominator_ne ha hx)
  have hEq : softAbs alpha =ᶠ[𝓝 x] (fun t => t*(Real.exp (2*alpha*t)+1)/(Real.exp (2*alpha*t)-1)) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    simp [softAbs,ht]
  convert hD.congr_of_eventuallyEq hEq using 1
  unfold softAbsSlope
  simp only [id_eq, Pi.mul_apply]
  field_simp [softAbs_denominator_ne ha hx]
  <;> ring

theorem softAbs_deriv_nonzero {alpha x : ℝ} (ha : 0 < alpha) (hx : x ≠ 0) :
    deriv (softAbs alpha) x = softAbsSlope alpha x := (softAbs_hasDerivAt_nonzero ha hx).deriv

end AxiomInfer.RMHMC

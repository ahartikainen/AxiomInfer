import AxiomInfer.Variational.StochasticRun
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
namespace AxiomInfer.Variational
open MeasureTheory
open scoped BigOperators

noncomputable def normSq {d : Nat} (x : Vec d) : ℝ := ∑ i,x i ^ 2
noncomputable def inner {d : Nat} (x y : Vec d) : ℝ := ∑ i,x i*y i

theorem norm_sq_nonneg {d : Nat} (x : Vec d) : 0 ≤ normSq x := Finset.sum_nonneg fun i _ => sq_nonneg _

theorem norm_sq_error {d : Nat} (x y : Vec d) (tol : ℝ) (ht : 0 ≤ tol)
    (h : ∀ i, |x i-y i| ≤ tol) : normSq (fun i => x i-y i) ≤ (d : ℝ)*tol^2 := by
  unfold normSq
  calc
    _ ≤ ∑ _i : Fin d,tol^2 := Finset.sum_le_sum fun i _ => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i-y i)) (h i) 2
    _ = _ := by simp

/-- The arithmetic error in the actual stochastic direction is allowed to
be biased and correlated with the ideal sample. Young's inequality
absorbs it in a separate deterministic error budget. -/
theorem inexact_direction_inner {d : Nat} (g v w : Vec d) :
    inner g v-normSq g/4-normSq (fun i => w i-v i) ≤ inner g w := by
  unfold inner normSq
  rw [Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (g i/2+(w i-v i))]

theorem inexact_direction_norm {d : Nat} (v w : Vec d) :
    normSq w ≤ 2*(normSq v+normSq (fun i => w i-v i)) := by
  unfold normSq
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (v i-(w i-v i))]

/-- Smooth ELBO lower model plus a certified pointwise gradient error.
This is the actual ascent direction, not an imaginary unbiased rounded
estimator. The lower model is required only on the proposed segment. -/
theorem inexact_ascent_lower {d : Nat} (old new eta L err : ℝ) (g v w : Vec d)
    (heta : 0 ≤ eta) (hL : 0 ≤ L) (herr : normSq (fun i => w i-v i) ≤ err)
    (hmodel : new-old ≥ eta*inner g w-L*eta^2*normSq w/2) :
    new-old ≥ eta*inner g v-eta*normSq g/4-eta*err-L*eta^2*(normSq v+err) := by
  have h1 := mul_le_mul_of_nonneg_left (inexact_direction_inner g v w) heta
  have h2 := mul_le_mul_of_nonneg_left (inexact_direction_norm v w) (show 0 ≤ L*eta^2/2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left herr (show 0 ≤ eta+L*eta^2 by positivity)
  nlinarith only [h1,h2,h3,hmodel]

/-- Conditional finite-variance ascent bound. For each fixed current
parameter state, the fresh ideal noise law has the correct expected
pathwise derivative. Numerical directions need not be unbiased. No
conditioning on numerical success is permitted by this theorem. -/
theorem expected_inexact_ascent {S : Type*} [MeasurableSpace S] (mu : Measure S) [IsProbabilityMeasure mu]
    {d : Nat} (g : Vec d) (v w : S → Vec d) (gain : S → ℝ) (eta L variance err : ℝ)
    (heta : 0 ≤ eta) (hL : 0 ≤ L) (hsmall : L*eta ≤ 1/4)
    (hi : Integrable (fun z => inner g (v z)) mu) (hn : Integrable (fun z => normSq (v z)) mu)
    (hgain : Integrable gain mu)
    (hmean : (∫ z,inner g (v z) ∂mu) = normSq g)
    (hmoment : (∫ z,normSq (v z) ∂mu) ≤ normSq g+variance)
    (herror : ∀ᵐ z ∂mu, normSq (fun i => w z i-v z i) ≤ err)
    (hmodel : ∀ᵐ z ∂mu, gain z ≥ eta*inner g (w z)-L*eta^2*normSq (w z)/2) :
    (∫ z,gain z ∂mu) ≥ eta*normSq g/2-L*eta^2*variance-(eta+L*eta^2)*err := by
  let c : ℝ := eta*normSq g/4+eta*err+L*eta^2*err
  let lower : S → ℝ := fun z => eta*inner g (v z)-L*eta^2*normSq (v z)-c
  have hlint : Integrable lower mu := ((hi.const_mul eta).sub (hn.const_mul (L*eta^2))).sub (integrable_const c)
  have hle : lower ≤ᵐ[mu] gain := by
    filter_upwards [herror,hmodel] with z he hm
    have hb := inexact_ascent_lower 0 (gain z) eta L err g (v z) (w z) heta hL he (by simpa using hm)
    dsimp [lower,c]
    linarith
  have hb := integral_mono_ae hlint hgain hle
  dsimp [lower] at hb
  have hsub : (∫ z, eta*inner g (v z)-L*eta^2*normSq (v z)-c ∂mu) =
      (∫ z, eta*inner g (v z)-L*eta^2*normSq (v z) ∂mu) - ∫ _z : S, c ∂mu := by
    simpa only [Pi.sub_apply] using (integral_sub ((hi.const_mul eta).sub (hn.const_mul (L*eta^2))) (integrable_const c))
  have hsub2 : (∫ z, eta*inner g (v z)-L*eta^2*normSq (v z) ∂mu) =
      (∫ z, eta*inner g (v z) ∂mu) - ∫ z, L*eta^2*normSq (v z) ∂mu := by
    simpa only [Pi.sub_apply] using (integral_sub (hi.const_mul eta) (hn.const_mul (L*eta^2)))
  rw [hsub,hsub2,integral_const_mul,integral_const_mul,integral_const] at hb
  simp at hb
  rw [hmean] at hb
  have h1 := mul_le_mul_of_nonneg_left hmoment (show 0 ≤ L*eta^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ eta*normSq g by exact mul_nonneg heta (norm_sq_nonneg g))
  dsimp [c] at hb
  nlinarith only [hb,h1,h2]

/-- Coordinatewise unbiasedness implies unbiased directional expectation.
The preceding pathwise differentiation and Gaussian-law theorems supply
these coordinate means when their model-specific integrability premises hold. -/
theorem mean_direction_from_coordinates {S : Type*} [MeasurableSpace S] (mu : Measure S)
    {d : Nat} (g : Vec d) (v : S → Vec d) (hi : ∀ i, Integrable (fun z => v z i) mu)
    (hm : ∀ i, (∫ z,v z i ∂mu) = g i) : (∫ z,inner g (v z) ∂mu) = normSq g := by
  unfold inner normSq
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (g i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,hm]
  ring

/-- A finite horizon expected stationarity budget for varying learning
rates and numerical tolerances. The per-step inequality is unconditional
in the fresh noise given the current state; averaging it over the prior
history gives the recurrence used here. -/
theorem stochastic_stationarity_budget (objective stationarity eta cost : Nat → ℝ) (upper : ℝ) (N : Nat)
    (hupper : ∀ k, objective k ≤ upper)
    (hstep : ∀ k, eta k*stationarity k/2 ≤ objective (k+1)-objective k+cost k) :
    (∑ k ∈ Finset.range N, eta k*stationarity k)/2 ≤ upper-objective 0+∑ k ∈ Finset.range N,cost k := by
  induction N with
  | zero => simp; exact hupper 0
  | succ N ih =>
    have ht : (∑ k ∈ Finset.range N, eta k*stationarity k)/2 ≤ objective N-objective 0+∑ k ∈ Finset.range N,cost k := by
      clear ih
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        linarith [ih,hstep n]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith [ht,hstep N,hupper (N+1)]

theorem stochastic_weighted_stationarity (objective stationarity eta cost : Nat → ℝ) (upper : ℝ) (N : Nat)
    (hupper : ∀ k, objective k ≤ upper)
    (hstep : ∀ k, eta k*stationarity k/2 ≤ objective (k+1)-objective k+cost k)
    (hpos : 0 < ∑ k ∈ Finset.range N,eta k) :
    (∑ k ∈ Finset.range N,eta k*stationarity k)/(∑ k ∈ Finset.range N,eta k) ≤
      2*(upper-objective 0+∑ k ∈ Finset.range N,cost k)/(∑ k ∈ Finset.range N,eta k) := by
  apply div_le_div_of_nonneg_right _ hpos.le
  linarith [stochastic_stationarity_budget objective stationarity eta cost upper N hupper hstep]

end AxiomInfer.Variational

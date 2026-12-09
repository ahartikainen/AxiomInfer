import AxiomInfer.Variational.ExpectedGradient
import Mathlib.Probability.Moments.Variance

set_option autoImplicit false
namespace AxiomInfer.Variational

open AxiomInfer.Numerics MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

structure FullRankGradient (V : Type*) (M : Type*) where
  location : V
  logDiagonal : V
  strictLower : M

/-- Use exactly the same triangular parameterization as fullRankTheta;
    upper-triangular entries never affect either the sample or gradient. -/
def factorBox {d : Nat} (sigma : Box d) (lower : Fin d → Fin d → ℚ) (i j : Fin d) : RatInterval :=
  if j < i then RatInterval.point (lower i j) else if i = j then sigma i else RatInterval.point 0

theorem factor_box_sound {d : Nat} (sigma : Box d) (logDiag : Vec d) (lower : Fin d → Fin d → ℚ)
    (hs : ∀ i, Contains (sigma i).real (Real.exp (logDiag i))) (i j : Fin d) :
    Contains (factorBox sigma lower i j).real (factorEntry logDiag (fun a b => (lower a b : ℝ)) i j) := by
  by_cases h : j < i
  · simp only [factorBox,factorEntry,h,if_true]
    exact rat_point_sound _
  · by_cases he : i = j
    · simp [factorBox,factorEntry,h,he,hs]
    · simp only [factorBox,factorEntry,h,he,if_false]
      exact rat_point_sound 0

/-- Complete fixed-noise dense Gaussian pathwise gradient enclosure. -/
def fullRankGradientBox {d : Nat} (p terms parts : Nat) (mu logDiag : Fin d → ℚ)
    (lower : Fin d → Fin d → ℚ) (noise : Box d) (G : Box d → Box d) :
    Option (FullRankGradient (Box d) (Fin d → Fin d → RatInterval)) := do
  let sigma ← scaleBoxes logDiag terms parts
  let theta := boxAffine p (HMC.boxPoint mu) (factorBox sigma lower) noise
  let g := G theta
  return ⟨g,logScaleGradient p g sigma noise,lowerGradientBox p g noise⟩

theorem full_rank_gradient_box_sound {d : Nat} (p terms parts : Nat) (mu logDiag : Fin d → ℚ)
    (lower : Fin d → Fin d → ℚ) (noise : Box d) (G : Box d → Box d) (g : Vec d → Vec d) (e : Vec d)
    (he : HMC.boxContains noise e) (hg : HMC.BoxOracle g G)
    (out : FullRankGradient (Box d) (Fin d → Fin d → RatInterval))
    (h : fullRankGradientBox p terms parts mu logDiag lower noise G = some out) :
    let theta := fullRankTheta (fun i => (mu i : ℝ)) (fun i => (logDiag i : ℝ)) e (fun i j => (lower i j : ℝ))
    HMC.boxContains out.location (g theta) ∧
      HMC.boxContains out.logDiagonal (fun i => g theta i*Real.exp (logDiag i : ℝ)*e i+1) ∧
      ∀ i j, Contains (out.strictLower i j).real (if j < i then g theta i*e j else 0) := by
  unfold fullRankGradientBox at h
  cases hs : scaleBoxes logDiag terms parts with
  | none => simp [hs] at h
  | some sigma =>
    simp [hs] at h
    rw [← h]
    have hsig := scale_boxes_sound logDiag terms parts sigma hs
    have ht := box_affine_sound p (HMC.boxPoint mu) (factorBox sigma lower) noise _ e _
      (HMC.box_point_sound mu) he (factor_box_sound sigma _ lower hsig)
    have hgrad := hg _ _ ht
    exact ⟨hgrad,log_scale_gradient_sound p _ _ _ _ _ _ hgrad hsig he,
      fun i j => lower_gradient_box_sound p _ _ _ _ hgrad he i j⟩

/-- Batch average of one pathwise gradient coordinate. The mean is formed
    before tolerance checking; no individual midpoint is fed into it. -/
def gradientMeanReadout (p n : Nat) (xs : Fin n → RatInterval) (tol : ℚ) : Option ℚ := do
  let a ← boxMean p n xs
  midpointIf a tol

theorem gradient_mean_readout_error (p n : Nat) (xs : Fin n → RatInterval) (x : Fin n → ℝ)
    (hx : ∀ i, Contains (xs i).real (x i)) (tol out : ℚ)
    (h : gradientMeanReadout p n xs tol = some out) :
    |(out : ℝ)-(∑ i,x i)/(n : ℝ)| ≤ (tol : ℝ) := by
  unfold gradientMeanReadout at h
  cases hm : boxMean p n xs with
  | none => simp [hm] at h
  | some a =>
    exact midpoint_if_error a _ tol out (box_mean_sound p n xs x hx a hm) (by simpa [hm] using h)

/-- Separate certified numerical error from sampling error. -/
theorem estimator_error_split (out sample expected tol mc : ℝ)
    (hnum : |out-sample| ≤ tol) (hstat : |sample-expected| ≤ mc) : |out-expected| ≤ tol+mc := by
  calc
    |out-expected| = |(out-sample)+(sample-expected)| := by congr 1 <;> ring
    _ ≤ |out-sample|+|sample-expected| := abs_add_le _ _
    _ ≤ tol+mc := add_le_add hnum hstat

/-- A finite collection of pairwise independent coordinates has variance
    equal to the sum of variances. This states the sampling-error law
    independently of a successful numerical enclosure. -/
theorem gradient_sum_variance {S : Type*} [MeasurableSpace S] (mu : Measure S) (n : Nat)
    (g : Fin n → S → ℝ) (hg : ∀ i, MemLp (g i) 2 mu)
    (hind : ∀ i j, i ≠ j → g i ⟂ᵢ[mu] g j) :
    variance (∑ i,g i) mu = ∑ i,variance (g i) mu := by
  exact IndepFun.variance_sum (fun i _ => hg i) (fun i _ j _ hij => hind i j hij)


/-- Independent Monte Carlo averages have variance decreasing as 1/n for
    identical marginal variances. This is separate from numerical error. -/
theorem gradient_mean_variance {S : Type*} [MeasurableSpace S] (mu : Measure S) (n : Nat)
    (g : Fin n → S → ℝ) (hg : ∀ i, MemLp (g i) 2 mu)
    (hind : ∀ i j, i ≠ j → g i ⟂ᵢ[mu] g j) :
    variance (fun x => (∑ i,g i x)/(n : ℝ)) mu = (∑ i,variance (g i) mu)/(n : ℝ)^2 := by
  have he : (fun x => (∑ i,g i x)/(n : ℝ)) = fun x => (n : ℝ)⁻¹ * (∑ i,g i) x := by
    funext x
    rw [Finset.sum_apply,div_eq_mul_inv,mul_comm]
  rw [he,variance_const_mul,gradient_sum_variance mu n g hg hind,div_eq_mul_inv,inv_pow,mul_comm]

theorem gradient_iid_mean_variance {S : Type*} [MeasurableSpace S] (mu : Measure S) (n : Nat) (hn : 0 < n)
    (g : Fin n → S → ℝ) (hg : ∀ i, MemLp (g i) 2 mu)
    (hind : ∀ i j, i ≠ j → g i ⟂ᵢ[mu] g j) (v : ℝ) (hvar : ∀ i, variance (g i) mu = v) :
    variance (fun x => (∑ i,g i x)/(n : ℝ)) mu = v/(n : ℝ) := by
  rw [gradient_mean_variance mu n g hg hind]
  simp only [hvar,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end AxiomInfer.Variational

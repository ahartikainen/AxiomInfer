import AxiomInfer.MCMC.RMHMC.ZeroMetricBox
import AxiomInfer.MCMC.RMHMC.SpectralNumericalDerivative

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics

/-- The diagonal extension is symmetric, including repeated eigenvalues. -/
theorem scalar_divdiff_swap (f : ℝ → ℝ) (x y : ℝ) :
    scalarDivDiff f x y = scalarDivDiff f y x := by
  by_cases h : x = y
  · subst y; rfl
  · rw [scalarDivDiff, if_neg h, scalarDivDiff, if_neg (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)] <;> ring

/-- The mean-value witness stays in the closed interval, even when the
spectral gap is zero. This avoids an eigenvalue separation assumption. -/
theorem scalar_divdiff_in_segment (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x y : ℝ) :
    ∃ c ∈ Set.Icc (min x y) (max x y), scalarDivDiff f x y = deriv f c := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    exact ⟨c, by simpa [min_eq_left h.le,max_eq_right h.le] using And.intro hc.1.le hc.2.le,
      by simpa [scalarDivDiff,h.ne] using he.symm⟩
  · subst y
    exact ⟨x,by simp,by simp [scalarDivDiff]⟩
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    refine ⟨c,by simpa [min_eq_right h.le,max_eq_left h.le] using And.intro hc.1.le hc.2.le,?_⟩
    rw [scalar_divdiff_swap f x y]
    simpa [scalarDivDiff,h.ne] using he.symm

/-- Enclose all divided differences of two uncertain eigenvalues by
bounding the scalar derivative on their hull. Fall back to the proved
universal [-1,1] bound if the scalar evaluator cannot certify the hull. -/
def softAbsHullDD (alpha : ℚ) (terms parts : Nat) (a b : RatInterval) : RatInterval :=
  match robustScalarMetricBox alpha terms parts (a.hull b) with
  | some m => m.slope
  | none => coarseSoftAbsDD

theorem softabs_hull_dd_sound (alpha : ℚ) (terms parts : Nat) (a b : RatInterval) (x y : ℝ)
    (ha : 0 < alpha) (hx : Contains a.real x) (hy : Contains b.real y) :
    Contains (softAbsHullDD alpha terms parts a b).real (scalarDivDiff (softAbs (alpha : ℝ)) x y) := by
  unfold softAbsHullDD
  cases hm : robustScalarMetricBox alpha terms parts (a.hull b) with
  | none => exact coarse_softabs_dd_sound _ _ _ (by exact_mod_cast ha)
  | some m =>
    obtain ⟨c,hc,he⟩ := scalar_divdiff_in_segment (softAbs (alpha : ℝ))
      (softAbs_differentiable _ (by exact_mod_cast ha)) x y
    have hcb : Contains (a.hull b).real c := by
      change (↑(min a.lo b.lo) : ℝ) ≤ c ∧ c ≤ (↑(max a.hi b.hi) : ℝ)
      push_cast
      exact ⟨(le_min ((min_le_left _ _).trans hx.1) ((min_le_right _ _).trans hy.1)).trans hc.1,
        hc.2.trans (max_le (hx.2.trans (le_max_left _ _)) (hy.2.trans (le_max_right _ _)))⟩
    rw [he]
    exact (robust_scalar_metric_box_sound _ _ _ _ _ hcb _ hm).2

/-- Use a certified quotient for disjoint ordered boxes; otherwise use
mean-value hull bounds. No uncertain gap is ever used as a divisor. -/
def softAbsOrderedQuotient (alpha : ℚ) (terms parts : Nat) (a b : RatInterval) : Option RatInterval := do
  let ma ← robustScalarMetricBox alpha terms parts a
  let mb ← robustScalarMetricBox alpha terms parts b
  (mb.mass.sub ma.mass).divPositive (b.sub a)

theorem softabs_ordered_quotient_sound (alpha : ℚ) (terms parts : Nat) (a b : RatInterval)
    (x y : ℝ) (hx : Contains a.real x) (hy : Contains b.real y) (o : RatInterval)
    (ho : softAbsOrderedQuotient alpha terms parts a b = some o) :
    Contains o.real (scalarDivDiff (softAbs (alpha : ℝ)) x y) := by
  unfold softAbsOrderedQuotient at ho
  cases hma : robustScalarMetricBox alpha terms parts a with
  | none => simp [hma] at ho
  | some ma =>
    cases hmb : robustScalarMetricBox alpha terms parts b with
    | none => simp [hma,hmb] at ho
    | some mb =>
      simp only [hma,hmb,Option.bind_some] at ho
      have hd := rat_sub_sound b a y x hy hx
      have hgap : 0 < (b.sub a).lo := by
        unfold RatInterval.divPositive RatInterval.recipPositive at ho
        split at ho
        · assumption
        · contradiction
      have hp : (0 : ℝ) < y-x := (show (0:ℝ) < ((b.sub a).lo : ℝ) by exact_mod_cast hgap).trans_le hd.1
      rw [scalarDivDiff,if_neg (by linarith : x ≠ y)]
      exact rat_div_positive_sound _ _ _ _ _ (rat_sub_sound _ _ _ _
        (robust_scalar_metric_box_sound _ _ _ _ _ hy _ hmb).1
        (robust_scalar_metric_box_sound _ _ _ _ _ hx _ hma).1) hd ho

def softAbsDDBox (alpha : ℚ) (terms parts : Nat) (a b : RatInterval) : RatInterval :=
  match softAbsOrderedQuotient alpha terms parts a b with
  | some o => o
  | none => match softAbsOrderedQuotient alpha terms parts b a with
    | some o => o
    | none => softAbsHullDD alpha terms parts a b

theorem softabs_dd_box_sound (alpha : ℚ) (terms parts : Nat) (a b : RatInterval) (x y : ℝ)
    (ha : 0 < alpha) (hx : Contains a.real x) (hy : Contains b.real y) :
    Contains (softAbsDDBox alpha terms parts a b).real (scalarDivDiff (softAbs (alpha : ℝ)) x y) := by
  unfold softAbsDDBox
  cases h : softAbsOrderedQuotient alpha terms parts a b with
  | some o => exact softabs_ordered_quotient_sound _ _ _ _ _ _ _ hx hy _ h
  | none =>
    cases h' : softAbsOrderedQuotient alpha terms parts b a with
    | some o =>
      rw [scalar_divdiff_swap _ x y]
      exact softabs_ordered_quotient_sound _ _ _ _ _ _ _ hy hx _ h'
    | none => exact softabs_hull_dd_sound _ _ _ _ _ _ _ ha hx hy

/-- A supplied exact spectral witness can now use computed coefficients
instead of an independently supplied divided-difference oracle. -/
def refinedSpectralDerivativeBox {d : Nat} (bits terms parts : Nat) (alpha : ℚ)
    (basis : BoxMat d) (s : Fin d → RatInterval) (e : BoxMat d) : BoxMat d :=
  boxSpectralDifferential bits basis (fun i j => softAbsDDBox alpha terms parts (s i) (s j)) e

theorem refined_spectral_derivative_box_sound {d : Nat} (bits terms parts : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (basis e : BoxMat d) (s : Fin d → RatInterval) (B : OrthogonalBasis d) (lambda : Vec d) (E : DenseMat d)
    (hb : matContains basis B.U) (hs : ∀ i, Contains (s i).real (lambda i)) (he : matContains e E) :
    matContains (refinedSpectralDerivativeBox bits terms parts alpha basis s e)
      (spectralDifferential B lambda (softAbs (alpha : ℝ)) E) := by
  exact box_spectral_differential_sound bits _ _ _ B lambda _ E hb he
    (fun i j => softabs_dd_box_sound alpha terms parts _ _ _ _ ha (hs i) (hs j))

end AxiomInfer.RMHMC

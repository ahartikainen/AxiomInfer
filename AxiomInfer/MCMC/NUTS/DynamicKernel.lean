import AxiomInfer.MCMC.NUTS.DyadicStopping
import AxiomInfer.MCMC.HMC.Kernel
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
namespace AxiomInfer.NUTS

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- A random initial offset in a dyadic window is an auxiliary variable.
Each rank-to-state map must preserve the same reference volume. For NUTS
these maps are powers of the signed, exact leapfrog bijection. The node
predicate depends on the window anchor, never on the chosen root rank. -/
structure WindowOps (S : Type*) [MeasurableSpace S] (D : Nat) where
  shift : Fin (2^D) → S ≃ᵐ S
  test : S → Nat → Nat → Bool
  measurableBlock : ∀ i j : Fin (2^D), Measurable (fun a => sameStopped (test a) D i.val j.val)

noncomputable def windowWeight {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (a : S) (i j : Fin (2^D)) : ℝ :=
  if sameStopped (o.test a) D i.val j.val then w (o.shift j a) else 0

noncomputable def windowTotal {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (a : S) (i : Fin (2^D)) : ℝ :=
  ∑ j, windowWeight o w a i j

noncomputable def windowMass {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (a : S) (i j : Fin (2^D)) : ℝ :=
  windowWeight o w a i j / windowTotal o w a i

theorem window_weight_nonneg {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : ∀ a, 0 < w a) (a : S) (i j : Fin (2^D)) :
    0 ≤ windowWeight o w a i j := by
  unfold windowWeight
  split <;> simp [(hw _).le]

theorem window_total_positive {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : ∀ a, 0 < w a) (a : S) (i : Fin (2^D)) :
    0 < windowTotal o w a i := by
  have hi : windowWeight o w a i i = w (o.shift i a) := by simp [windowWeight, same_stopped_refl]
  unfold windowTotal
  exact lt_of_lt_of_le (hi ▸ hw (o.shift i a)) (Finset.single_le_sum (fun j _ => window_weight_nonneg o w hw a i j) (Finset.mem_univ i))

theorem window_mass_nonneg {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : ∀ a, 0 < w a) (a : S) (i j : Fin (2^D)) :
    0 ≤ windowMass o w a i j := div_nonneg (window_weight_nonneg o w hw a i j) (window_total_positive o w hw a i).le

theorem window_mass_total {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : ∀ a, 0 < w a) (a : S) (i : Fin (2^D)) :
    (∑ j, windowMass o w a i j) = 1 := by
  unfold windowMass
  rw [← Finset.sum_div]
  exact div_self (window_total_positive o w hw a i).ne'

theorem window_weight_measurable {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (i j : Fin (2^D)) :
    Measurable (fun a => windowWeight o w a i j) := by
  unfold windowWeight
  exact (hw.comp (o.shift j).measurable).ite ((o.measurableBlock i j) (MeasurableSet.singleton true)) measurable_const

theorem window_mass_measurable {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (i j : Fin (2^D)) :
    Measurable (fun a => windowMass o w a i j) :=
  (window_weight_measurable o w hw i j).div (Finset.measurable_sum _ fun k _ => window_weight_measurable o w hw i k)

/-- Pairwise mass identity on the common anchor. This is derived from
actual stopped blocks, not assumed as a root law. -/
theorem window_flux {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (a : S) (i j : Fin (2^D)) :
    w (o.shift i a) * windowMass o w a i j = w (o.shift j a) * windowMass o w a j i := by
  by_cases h : sameStopped (o.test a) D i.val j.val = true
  · have hs := same_stopped_symm (o.test a) D i.val j.val h
    have ht : windowTotal o w a i = windowTotal o w a j := by
      apply Finset.sum_congr rfl
      intro k _
      unfold windowWeight
      rw [same_stopped_row (o.test a) D i.val j.val h k.val]
    simp only [windowMass,windowWeight,h,hs,if_true,ht]
    ring
  · have hs : sameStopped (o.test a) D j.val i.val ≠ true := by
      intro he
      exact h (same_stopped_symm (o.test a) D j.val i.val he)
    simp [windowMass,windowWeight,h,hs]

/-- Uniform offset, then multinomial selection from the actual stopped
block. The anchor is reconstructed by the inverse of the offset map. -/
noncomputable def dynamicKernel {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) : Kernel S S where
  toFun x := Measure.sum (fun ij : Fin (2^D) × Fin (2^D) =>
    ENNReal.ofReal (windowMass o w ((o.shift ij.1).symm x) ij.1 ij.2 / (2^D : ℕ)) •
      Measure.dirac (o.shift ij.2 ((o.shift ij.1).symm x)))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [Measure.sum_apply _ hB, tsum_fintype, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    apply Finset.measurable_sum
    intro ij _
    exact (((window_mass_measurable o w hw ij.1 ij.2).comp (o.shift ij.1).symm.measurable).div_const _).ennreal_ofReal.mul
      ((measurable_const.indicator hB).comp ((o.shift ij.2).measurable.comp (o.shift ij.1).symm.measurable))

theorem dynamic_kernel_apply {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (x : S) (B : Set S) (hB : MeasurableSet B) :
    dynamicKernel o w hw x B = ∑ ij : Fin (2^D) × Fin (2^D),
      ENNReal.ofReal (windowMass o w ((o.shift ij.1).symm x) ij.1 ij.2 / (2^D : ℕ)) *
      B.indicator (1 : S → ℝ≥0∞) (o.shift ij.2 ((o.shift ij.1).symm x)) := by
  change (Measure.sum (fun ij : Fin (2^D) × Fin (2^D) => _ • Measure.dirac (o.shift ij.2 ((o.shift ij.1).symm x)))) B = _
  simp [Measure.sum_apply _ hB, tsum_fintype, Measure.dirac_apply' _ hB]

theorem dynamic_kernel_markov {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (hp : ∀ a, 0 < w a) :
    IsMarkovKernel (dynamicKernel o w hw) := by
  constructor
  intro x
  constructor
  rw [dynamic_kernel_apply o w hw x Set.univ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div, window_mass_total o w hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (↑(2^D : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_one, div_self hn, ENNReal.ofReal_one]
  · intro ij _
    exact div_nonneg (window_mass_nonneg o w hp _ _ _) (by positivity)

/-- Contribution of one ordered pair of offsets to the stationary flux. -/
noncomputable def pairFlow {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (A B : Set S) (ij : Fin (2^D) × Fin (2^D)) (x : S) : ℝ≥0∞ :=
  ENNReal.ofReal (w x * (windowMass o w ((o.shift ij.1).symm x) ij.1 ij.2 / (2^D : ℕ))) *
    (A.indicator (1 : S → ℝ≥0∞) x * B.indicator (1 : S → ℝ≥0∞) (o.shift ij.2 ((o.shift ij.1).symm x)))

theorem pair_flow_measurable {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ij : Fin (2^D) × Fin (2^D)) : Measurable (pairFlow o w A B ij) := by
  unfold pairFlow
  exact (hw.mul (((window_mass_measurable o w hw ij.1 ij.2).comp (o.shift ij.1).symm.measurable).div_const _)).ennreal_ofReal.mul
    ((measurable_const.indicator hA).mul ((measurable_const.indicator hB).comp ((o.shift ij.2).measurable.comp (o.shift ij.1).symm.measurable)))

theorem pair_flow_swap {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (A B : Set S) (i j : Fin (2^D)) (a : S) :
    pairFlow o w A B (i,j) (o.shift i a) = pairFlow o w B A (j,i) (o.shift j a) := by
  simp only [pairFlow, MeasurableEquiv.symm_apply_apply]
  rw [← mul_div_assoc, ← mul_div_assoc, window_flux o w a i j, mul_comm (A.indicator (1 : S → ℝ≥0∞) (o.shift i a))]

theorem dynamic_flow_sum {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (hp : ∀ a, 0 < w a)
    (μ : Measure S) (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ x in A, dynamicKernel o w hw x B ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∑ ij : Fin (2^D) × Fin (2^D), ∫⁻ x, pairFlow o w A B ij x ∂μ := by
  rw [← lintegral_indicator hA, lintegral_withDensity_eq_lintegral_mul μ hw.ennreal_ofReal
    ((dynamicKernel o w hw).measurable_coe hB |>.indicator hA)]
  have he : (fun x => ENNReal.ofReal (w x) * A.indicator (fun x => dynamicKernel o w hw x B) x) =
      fun x => ∑ ij : Fin (2^D) × Fin (2^D), pairFlow o w A B ij x := by
    funext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, dynamic_kernel_apply o w hw x B hB, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      simp only [pairFlow, Set.indicator_of_mem hx, Pi.one_apply, one_mul, ENNReal.ofReal_mul (hp x).le, mul_assoc]
    · simp [pairFlow,hx]
  change (∫⁻ x, ENNReal.ofReal (w x) * A.indicator (fun x => dynamicKernel o w hw x B) x ∂μ) = _
  rw [he]
  calc
    _ = ∫⁻ x, ∑' ij : Fin (2^D) × Fin (2^D), pairFlow o w A B ij x ∂μ := by simp [tsum_fintype]
    _ = _ := by
      rw [lintegral_tsum (fun ij => (pair_flow_measurable o w hw A B hA hB ij).aemeasurable), tsum_fintype]

/-- Actual continuous phase-space detailed balance for the conservative
stopped-dyadic multinomial kernel, under volume-preserving offsets and
measurable root-independent node tests. -/
theorem dynamic_kernel_reversible {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (hp : ∀ a, 0 < w a)
    (μ : Measure S) (hv : ∀ i, MeasurePreserving (o.shift i) μ μ) :
    (dynamicKernel o w hw).IsReversible (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  intro A B hA hB
  rw [dynamic_flow_sum o w hw hp μ A B hA hB, dynamic_flow_sum o w hw hp μ B A hB hA]
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin (2^D)) (Fin (2^D)))]
  apply Finset.sum_congr rfl
  intro ij _
  change (∫⁻ x, pairFlow o w A B (ij.2,ij.1) x ∂μ) = ∫⁻ x, pairFlow o w B A ij x ∂μ
  rw [← (hv ij.2).lintegral_comp (pair_flow_measurable o w hw A B hA hB (ij.2,ij.1)),
    ← (hv ij.1).lintegral_comp (pair_flow_measurable o w hw B A hB hA ij)]
  exact lintegral_congr (fun a => pair_flow_swap o w A B ij.2 ij.1 a)

theorem dynamic_kernel_invariant {S : Type*} [MeasurableSpace S] {D : Nat}
    (o : WindowOps S D) (w : S → ℝ) (hw : Measurable w) (hp : ∀ a, 0 < w a)
    (μ : Measure S) (hv : ∀ i, MeasurePreserving (o.shift i) μ μ) :
    (dynamicKernel o w hw).Invariant (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  letI := dynamic_kernel_markov o w hw hp
  exact (dynamic_kernel_reversible o w hw hp μ hv).invariant

end AxiomInfer.NUTS

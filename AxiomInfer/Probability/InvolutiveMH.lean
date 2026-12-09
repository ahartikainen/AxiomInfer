import AxiomInfer.Probability.Continuous
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

set_option autoImplicit false

namespace AxiomInfer.Continuous

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Metropolis acceptance for a deterministic volume-preserving involution.
Zero-density states have zero incoming stationary mass; the ratio uses the
standard extended-nonnegative-real division convention there. -/
noncomputable def involutiveAcceptance {S : Type*} (w : S → ℝ≥0∞)
    (T : S → S) (x : S) : ℝ≥0∞ := min 1 (w (T x) / w x)

theorem involutive_acceptance_le_one {S : Type*} (w : S → ℝ≥0∞)
    (T : S → S) (x : S) : involutiveAcceptance w T x ≤ 1 := min_le_left _ _

theorem involutive_acceptance_measurable {S : Type*} [MeasurableSpace S]
    (w : S → ℝ≥0∞) (T : S → S) (hw : Measurable w) (hT : Measurable T) :
    Measurable (involutiveAcceptance w T) := by
  exact measurable_const.min ((hw.comp hT).div hw)

/-- The actual accepted probability flux is the minimum of the two weights.
Finiteness excludes undefined ratios at infinite-density points. -/
theorem involutive_accepted_flux {S : Type*} (w : S → ℝ≥0∞)
    (T : S → S) (x : S) (hw : w x ≠ ∞) :
    w x * involutiveAcceptance w T x = min (w x) (w (T x)) := by
  by_cases hz : w x = 0
  · simp [hz]
  · rw [involutiveAcceptance, mul_min, mul_one, ENNReal.mul_div_cancel hz hw]

/-- A measurable two-point Markov transition: accept the proposed state or
hold the current state. This is a genuine Mathlib probability kernel. -/
noncomputable def moveOrHold {S : Type*} [MeasurableSpace S]
    (T : S → S) (hT : Measurable T) (a : S → ℝ≥0∞) (ha : Measurable a) : Kernel S S where
  toFun x := a x • Measure.dirac (T x) + (1 - a x) • Measure.dirac x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have hb : Measurable (s.indicator (1 : S → ℝ≥0∞)) := measurable_const.indicator hs
    exact (ha.mul (hb.comp hT)).add ((measurable_const.sub ha).mul hb)

theorem move_or_hold_markov {S : Type*} [MeasurableSpace S]
    (T : S → S) (hT : Measurable T) (a : S → ℝ≥0∞) (ha : Measurable a)
    (ha1 : ∀ x, a x ≤ 1) : IsMarkovKernel (moveOrHold T hT a ha) := by
  constructor
  intro x
  constructor
  change (a x • Measure.dirac (T x) + (1 - a x) • Measure.dirac x) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le (ha1 x)

/-- Explicit formula for the mass assigned to a measurable event. -/
theorem move_or_hold_apply {S : Type*} [MeasurableSpace S]
    (T : S → S) (hT : Measurable T) (a : S → ℝ≥0∞) (ha : Measurable a)
    (x : S) (B : Set S) (hB : MeasurableSet B) :
    moveOrHold T hT a ha x B =
      a x * B.indicator (1 : S → ℝ≥0∞) (T x) +
      (1 - a x) * B.indicator (1 : S → ℝ≥0∞) x := by
  change (a x • Measure.dirac (T x) + (1 - a x) • Measure.dirac x) B = _
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]

/-- Mass flowing from A to B splits into an accepted edge and a holding
edge. The factors are ordered explicitly for the balance proof. -/
theorem move_or_hold_flow {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (w : S → ℝ≥0∞) (hw : Measurable w)
    (T : S → S) (hT : Measurable T) (a : S → ℝ≥0∞) (ha : Measurable a)
    (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ x in A, moveOrHold T hT a ha x B ∂μ.withDensity w) =
      ∫⁻ x, (w x * a x) * (A.indicator (1 : S → ℝ≥0∞) x * B.indicator (1 : S → ℝ≥0∞) (T x)) +
        (w x * (1 - a x)) * (A.indicator (1 : S → ℝ≥0∞) x * B.indicator (1 : S → ℝ≥0∞) x) ∂μ := by
  rw [← lintegral_indicator hA, lintegral_withDensity_eq_lintegral_mul μ hw
    ((moveOrHold T hT a ha).measurable_coe hB |>.indicator hA)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul, move_or_hold_apply T hT a ha x B hB,
      mul_add, mul_assoc]
  · simp [Set.indicator_of_notMem hx]

/-- A measurable volume-preserving involution with symmetric accepted flux
is reversible. This proof includes both accepted and rejected moves. -/
theorem move_or_hold_reversible {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (w : S → ℝ≥0∞) (hw : Measurable w)
    (T : S → S) (hT : MeasurePreserving T μ μ) (hinv : Function.Involutive T)
    (a : S → ℝ≥0∞) (ha : Measurable a)
    (hflux : ∀ x, w (T x) * a (T x) = w x * a x) :
    (moveOrHold T hT.measurable a ha).IsReversible (μ.withDensity w) := by
  intro A B hA hB
  rw [move_or_hold_flow μ w hw T hT.measurable a ha A B hA hB,
      move_or_hold_flow μ w hw T hT.measurable a ha B A hB hA]
  have hma : Measurable (A.indicator (1 : S → ℝ≥0∞)) := measurable_const.indicator hA
  have hmb : Measurable (B.indicator (1 : S → ℝ≥0∞)) := measurable_const.indicator hB
  have hmAB : Measurable (fun x => (w x * a x) *
      (A.indicator (1 : S → ℝ≥0∞) x * B.indicator (1 : S → ℝ≥0∞) (T x))) :=
    (hw.mul ha).mul (hma.mul (hmb.comp hT.measurable))
  have hmBA : Measurable (fun x => (w x * a x) *
      (B.indicator (1 : S → ℝ≥0∞) x * A.indicator (1 : S → ℝ≥0∞) (T x))) :=
    (hw.mul ha).mul (hmb.mul (hma.comp hT.measurable))
  rw [lintegral_add_left hmAB, lintegral_add_left hmBA]
  congr 1
  · rw [← hT.lintegral_comp hmBA]
    apply lintegral_congr
    intro x
    rw [hflux x, hinv x, mul_comm (A.indicator (1 : S → ℝ≥0∞) x)]
  · apply lintegral_congr
    intro x
    rw [mul_comm (A.indicator (1 : S → ℝ≥0∞) x)]

/-- Exact continuous-state Metropolis correction for the specific proposal.
It is not a generic stochastic-proposal MH theorem. -/
noncomputable def involutiveMH {S : Type*} [MeasurableSpace S]
    (w : S → ℝ≥0∞) (hw : Measurable w) (T : S → S) (hT : Measurable T) : Kernel S S :=
  moveOrHold T hT (involutiveAcceptance w T) (involutive_acceptance_measurable w T hw hT)

theorem involutive_mh_markov {S : Type*} [MeasurableSpace S]
    (w : S → ℝ≥0∞) (hw : Measurable w) (T : S → S) (hT : Measurable T) :
    IsMarkovKernel (involutiveMH w hw T hT) :=
  move_or_hold_markov T hT _ _ (involutive_acceptance_le_one w T)

theorem involutive_mh_reversible {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (w : S → ℝ≥0∞) (hw : Measurable w) (hf : ∀ x, w x ≠ ∞)
    (T : S → S) (hT : MeasurePreserving T μ μ) (hinv : Function.Involutive T) :
    (involutiveMH w hw T hT.measurable).IsReversible (μ.withDensity w) := by
  apply move_or_hold_reversible μ w hw T hT hinv
  intro x
  rw [involutive_accepted_flux w T (T x) (hf _), involutive_accepted_flux w T x (hf _),
    hinv x, min_comm]

theorem involutive_mh_invariant {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (w : S → ℝ≥0∞) (hw : Measurable w) (hf : ∀ x, w x ≠ ∞)
    (T : S → S) (hT : MeasurePreserving T μ μ) (hinv : Function.Involutive T) :
    (involutiveMH w hw T hT.measurable).Invariant (μ.withDensity w) := by
  letI : IsMarkovKernel (involutiveMH w hw T hT.measurable) := involutive_mh_markov w hw T hT.measurable
  exact (involutive_mh_reversible μ w hw hf T hT hinv).invariant

end AxiomInfer.Continuous

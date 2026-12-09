import AxiomInfer.MCMC.RMHMC.ConditionalMomentum
import AxiomInfer.MCMC.RealMetropolis

set_option autoImplicit false
namespace AxiomInfer.Continuous

open MeasureTheory ProbabilityTheory AxiomInfer.Numerics
open scoped ENNReal ProbabilityTheory

/-- Joint forward proposal density; the swapped pair evaluates reverse flux. -/
noncomputable def pairFlux {S : Type*} (w : S → ℝ) (q : S → S → ℝ) (z : S × S) : ℝ :=
  w z.1 * q z.1 z.2

noncomputable def pairAcceptance {S : Type*} (w : S → ℝ) (q : S → S → ℝ) (z : S × S) : ℝ≥0∞ :=
  ENNReal.ofReal (Finite.acceptance (pairFlux w q z) (pairFlux w q z.swap))

theorem pair_acceptance_measurable {S : Type*} [MeasurableSpace S]
    (w : S → ℝ) (q : S → S → ℝ) (hw : Measurable w) (hq : Measurable (Function.uncurry q)) :
    Measurable (pairAcceptance w q) := by
  have hf : Measurable (pairFlux w q) := (hw.comp measurable_fst).mul hq
  unfold pairAcceptance Finite.acceptance
  exact (measurable_const.piecewise (hf (measurableSet_singleton (0 : ℝ)))
    (measurable_const.min ((hf.comp measurable_swap).div hf))).ennreal_ofReal

theorem pair_acceptance_le_one {S : Type*} (w : S → ℝ) (q : S → S → ℝ) (z : S × S) :
    pairAcceptance w q z ≤ 1 := by
  unfold pairAcceptance
  exact ENNReal.ofReal_le_one.mpr (Finite.acceptance_le_one _ _)

theorem pair_flux_symmetric {S : Type*} (w : S → ℝ) (q : S → S → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hq : ∀ x y, 0 ≤ q x y) (z : S × S) :
    ENNReal.ofReal (pairFlux w q z.swap) * pairAcceptance w q z.swap =
      ENNReal.ofReal (pairFlux w q z) * pairAcceptance w q z := by
  have ha : 0 ≤ pairFlux w q z := mul_nonneg (hw _) (hq _ _)
  have hb : 0 ≤ pairFlux w q z.swap := mul_nonneg (hw _) (hq _ _)
  simp only [pairAcceptance, Prod.swap_swap, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  rw [Finite.accepted_flux_symmetric hb ha]

/-- Proposal density with respect to a common sigma-finite reference measure. -/
noncomputable def densityProposal {S : Type*} [MeasurableSpace S] (mu : Measure S) [SFinite mu]
    (q : S → S → ℝ) : Kernel S S := (Kernel.const S mu).withDensity (fun x y => ENNReal.ofReal (q x y))

theorem density_proposal_markov {S : Type*} [MeasurableSpace S] (mu : Measure S) [SFinite mu]
    (q : S → S → ℝ) (hq : Measurable (Function.uncurry q))
    (hn : ∀ x, (∫⁻ y, ENNReal.ofReal (q x y) ∂mu) = 1) : IsMarkovKernel (densityProposal mu q) := by
  constructor
  intro x
  constructor
  rw [densityProposal, Kernel.withDensity_apply _ hq.ennreal_ofReal, Kernel.const_apply,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hn]

noncomputable def pairMH {S : Type*} [MeasurableSpace S] (w : S → ℝ) (q : S → S → ℝ)
    (hw : Measurable w) (hq : Measurable (Function.uncurry q)) : Kernel (S × S) (S × S) :=
  moveOrHold Prod.swap measurable_swap (pairAcceptance w q) (pair_acceptance_measurable w q hw hq)

/-- Refresh the candidate, accept/reject the swap, then discard the auxiliary candidate. -/
noncomputable def densityMH {S : Type*} [MeasurableSpace S] (mu : Measure S) [SFinite mu]
    (w : S → ℝ) (q : S → S → ℝ) (hw : Measurable w) (hq : Measurable (Function.uncurry q)) : Kernel S S :=
  RMHMC.conditionalPositionKernel (densityProposal mu q) (pairMH w q hw hq)

theorem density_mh_markov {S : Type*} [MeasurableSpace S] (mu : Measure S) [SFinite mu]
    (w : S → ℝ) (q : S → S → ℝ) (hw : Measurable w) (hq : Measurable (Function.uncurry q))
    (hn : ∀ x, (∫⁻ y, ENNReal.ofReal (q x y) ∂mu) = 1) : IsMarkovKernel (densityMH mu w q hw hq) := by
  letI := density_proposal_markov mu q hq hn
  letI : IsMarkovKernel (pairMH w q hw hq) := move_or_hold_markov _ _ _ _ (pair_acceptance_le_one w q)
  exact RMHMC.conditional_position_markov _ _

theorem density_mh_invariant {S : Type*} [MeasurableSpace S] (mu : Measure S) [SFinite mu]
    (w : S → ℝ) (q : S → S → ℝ) (hw : Measurable w) (hq : Measurable (Function.uncurry q))
    (hw0 : ∀ x, 0 ≤ w x) (hq0 : ∀ x y, 0 ≤ q x y)
    (hn : ∀ x, (∫⁻ y, ENNReal.ofReal (q x y) ∂mu) = 1)
    [IsProbabilityMeasure (mu.withDensity (fun x => ENNReal.ofReal (w x)))] :
    (densityMH mu w q hw hq).Invariant (mu.withDensity (fun x => ENNReal.ofReal (w x))) := by
  letI := density_proposal_markov mu q hq hn
  letI : IsMarkovKernel (pairMH w q hw hq) := move_or_hold_markov _ _ _ _ (pair_acceptance_le_one w q)
  apply RMHMC.conditional_position_invariant
  haveI : IsSFiniteKernel ((Kernel.const S mu).withDensity (fun x y => ENNReal.ofReal (q x y))) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  unfold densityProposal
  rw [Measure.withDensity_compProd_withDensity hw.ennreal_ofReal hq.ennreal_ofReal, Measure.compProd_const]
  have he : (fun z : S × S => ENNReal.ofReal (w z.1) * ENNReal.ofReal (q z.1 z.2)) =
      fun z => ENNReal.ofReal (pairFlux w q z) := by
    funext z
    rw [← ENNReal.ofReal_mul (hw0 z.1)]
    rfl
  rw [he]
  letI : IsMarkovKernel (moveOrHold Prod.swap measurable_swap (pairAcceptance w q)
      (pair_acceptance_measurable w q hw hq)) := move_or_hold_markov _ _ _ _ (pair_acceptance_le_one w q)
  change (moveOrHold Prod.swap measurable_swap (pairAcceptance w q)
    (pair_acceptance_measurable w q hw hq)).Invariant _
  exact (move_or_hold_reversible (mu.prod mu) _ ((hw.comp measurable_fst).mul hq).ennreal_ofReal
    Prod.swap Measure.measurePreserving_swap Prod.swap_swap _ _ (pair_flux_symmetric w q hw0 hq0)).invariant

/-- Numerical decision uses both forward and reverse densities for the SAME
    candidate. Candidate generation is a separate certified oracle. -/
def boxDensityMH (wx wy qxy qyx u : RatInterval) : Option Bool :=
  Finite.checkedFlux (wx.mul qxy) (wy.mul qyx) u

theorem box_density_mh_sound (wx wy qxy qyx u : RatInterval) (a b c d r : ℝ)
    (ha : Contains wx.real a) (hb : Contains wy.real b) (hc : Contains qxy.real c) (hd : Contains qyx.real d)
    (hu : Contains u.real r) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hr : 0 ≤ r ∧ r < 1) (out : Bool) (ho : boxDensityMH wx wy qxy qyx u = some out) :
    out = decide (r < Finite.acceptance (a*c) (b*d)) :=
  Finite.checked_flux_sound _ _ _ _ _ _ (rat_mul_sound _ _ _ _ ha hc) (rat_mul_sound _ _ _ _ hb hd) hu
    (mul_nonneg ha0 hc0) (mul_nonneg hb0 hd0) hr out ho


/-- The state update uses the same candidate whose forward and reverse
    fluxes were enclosed. An unresolved comparison produces no state. -/
def boxDensityTransition {B : Type*} (current candidate : B) (wx wy qxy qyx u : RatInterval) : Option B :=
  (boxDensityMH wx wy qxy qyx u).map (fun yes => if yes then candidate else current)

theorem box_density_transition_sound {B S : Type*} (R : B → S → Prop) (current candidate : B)
    (x y : S) (hx : R current x) (hy : R candidate y)
    (wx wy qxy qyx u : RatInterval) (a b c d r : ℝ)
    (ha : Contains wx.real a) (hb : Contains wy.real b) (hc : Contains qxy.real c) (hd : Contains qyx.real d)
    (hu : Contains u.real r) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hr : 0 ≤ r ∧ r < 1) (out : B) (ho : boxDensityTransition current candidate wx wy qxy qyx u = some out) :
    R out (if r < Finite.acceptance (a*c) (b*d) then y else x) := by
  unfold boxDensityTransition at ho
  cases hs : boxDensityMH wx wy qxy qyx u with
  | none => simp [hs] at ho
  | some yes =>
    have he := box_density_mh_sound wx wy qxy qyx u a b c d r ha hb hc hd hu ha0 hb0 hc0 hd0 hr yes hs
    simp [hs] at ho
    rw [← ho,he]
    by_cases hr' : r < Finite.acceptance (a*c) (b*d)
    · simpa [hr'] using hy
    · simpa [hr'] using hx

end AxiomInfer.Continuous

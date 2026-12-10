import AxiomInfer.Variational.GeneratedADVI
import AxiomInfer.Variational.RawSource

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.Variational
open AxiomInfer.Probability AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Classical

def rawBatchDraws {n d t : Nat} (x : RawBatch n d t) : DrawBatch ℝ n d :=
  fun j i => List.ofFn (fun k : Fin t => rawDraw (x j i k))

noncomputable def batchSuccessEvent (n d t : Nat) : Set (PairBatch n d t) :=
  univ.pi (fun _ => HMC.allGaussianSuccess d t)

theorem batch_success_event_measurable (n d t : Nat) : MeasurableSet (batchSuccessEvent n d t) :=
  MeasurableSet.univ_pi (fun _ => HMC.all_gaussian_success_measurable d t)

theorem pair_batch_success_restrict (n d t : Nat) :
    (pairBatchLaw n d t).restrict (batchSuccessEvent n d t) = batchSuccessSource n d t := by
  unfold pairBatchLaw batchSuccessEvent batchSuccessSource
  rw [Measure.restrict_pi_pi]
  rfl

noncomputable def rawBatchSuccess (n d t : Nat) : Set (RawBatch n d t) :=
  rawBatchPairs ⁻¹' batchSuccessEvent n d t

noncomputable def rawBatchValues {n d t : Nat} (x : RawBatch n d t) : Fin n → Vec d :=
  fun j i => firstGaussianValue t (rawBatchPairs x j i)

theorem raw_batch_success_measurable (n d t : Nat) : MeasurableSet (rawBatchSuccess n d t) :=
  (batch_success_event_measurable n d t).preimage (raw_batch_pairs_measurable n d t)

theorem raw_batch_success_pushforward (n d t : Nat) :
    ((rawBatchLaw n d t).restrict (rawBatchSuccess n d t)).map rawBatchPairs = batchSuccessSource n d t := by
  rw [← pair_batch_success_restrict]
  ext s hs
  have hm := raw_batch_pairs_measurable n d t
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm), ← raw_batch_pairs_law,
    Measure.restrict_apply hs, Measure.map_apply hm (hs.inter (batch_success_event_measurable n d t))]
  rfl

theorem raw_batch_gaussian_law (n d t : Nat) :
    ((rawBatchLaw n d t).restrict (rawBatchSuccess n d t)).map rawBatchValues =
      (retrySuccess t ^ d)^n • Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  have hm : Measurable (fun (x : PairBatch n d t) j i => firstGaussianValue t (x j i)) :=
    Measurable.of_eval (fun j => Measurable.of_eval (fun i => (first_value_measurable t).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply j))))
  change ((rawBatchLaw n d t).restrict (rawBatchSuccess n d t)).map
    ((fun (x : PairBatch n d t) j i => firstGaussianValue t (x j i)) ∘ rawBatchPairs) = _
  rw [← Measure.map_map hm (raw_batch_pairs_measurable n d t), raw_batch_success_pushforward, batch_gaussian_success_law]

theorem raw_batch_values_measurable (n d t : Nat) : Measurable (rawBatchValues (n := n) (d := d) (t := t)) := by
  apply Measurable.of_eval; intro j
  apply Measurable.of_eval; intro i
  exact (first_value_measurable t).comp ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    (raw_batch_pairs_measurable n d t)))

/-- Genuine exhaustion depends only on the independent raw tape. Its
complement has the product success mass, including empty-index cases. -/
theorem raw_batch_success_mass (n d t : Nat) : rawBatchLaw n d t (rawBatchSuccess n d t) = (retrySuccess t ^ d)^n := by
  have h := congrArg (fun (mu : Measure (Fin n → Vec d)) => mu univ) (raw_batch_gaussian_law n d t)
  rw [Measure.map_apply (raw_batch_values_measurable n d t) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
  exact h

/-- The expected gain of a capped update which holds on genuine exhaustion
is its uncapped Gaussian-batch gain multiplied by the success probability.
This does not condition on numerical certification success. -/
theorem raw_batch_capped_expectation (n d t : Nat) (f : (Fin n → Vec d) → ℝ)
    (hf : Measurable f) :
    (∫ x, (rawBatchSuccess n d t).indicator (fun x => f (rawBatchValues x)) x ∂rawBatchLaw n d t) =
      ((retrySuccess t ^ d)^n).toReal * (∫ z, f z ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => gaussianReal 0 1))) := by
  rw [integral_indicator (raw_batch_success_measurable n d t),
    ← integral_map_of_stronglyMeasurable (raw_batch_values_measurable n d t) hf.stronglyMeasurable,
    raw_batch_gaussian_law, integral_smul_measure, smul_eq_mul]

/-- Pointwise equality of the actual list-driven ideal ADVI sampler with
its product-source representation, including genuine capped exhaustion. -/
theorem raw_batch_ideal_eq {n d t : Nat} (x : RawBatch n d t)
    (hv : ∀ j i k, HMC.ValidGaussianDraw (rawDraw (x j i k))) :
    idealGeneratedBatch (rawBatchDraws x) =
      if x ∈ rawBatchSuccess n d t then some (rawBatchValues x) else none := by
  classical
  let m : HMC.DiagonalMass d := ⟨fun _ => 1, fun _ => by norm_num⟩
  have hm (j : Fin n) : HMC.generatedMomentum (fun _ => 1) (rawBatchDraws x j) =
      if rawBatchPairs x j ∈ HMC.allGaussianSuccess d t then some (rawBatchValues x j) else none := by
    have he := HMC.raw_momentum_pair_eq m (fun i k => rawDraw (x j i k)) (hv j)
    have hp : HMC.rawPairs (fun i k => rawDraw (x j i k)) = rawBatchPairs x j := rfl
    rw [hp] at he
    have hpm : HMC.pairMomentum m (rawBatchPairs x j) = rawBatchValues x j := by
      funext i
      simp [HMC.pairMomentum, scaleGaussian, m, rawBatchValues]
    rw [hpm] at he
    have hvone : (fun i => (m.variance i : ℝ)) = (fun _ : Fin d => 1) := by
      funext i
      simp [m]
    have hd : (fun i : Fin d => List.ofFn (fun k : Fin t => rawDraw (x j i k))) = rawBatchDraws x j := rfl
    rw [hvone,hd] at he
    by_cases hh : rawBatchPairs x j ∈ HMC.allGaussianSuccess d t
    · rw [if_pos hh] at he ⊢
      exact he
    · rw [if_neg hh] at he ⊢
      exact he
  unfold idealGeneratedBatch
  by_cases h : x ∈ rawBatchSuccess n d t
  · rw [if_pos h, HMC.gather_options_some]
    intro j
    have hall : ∀ j, rawBatchPairs x j ∈ HMC.allGaussianSuccess d t := by
      simpa [rawBatchSuccess, batchSuccessEvent, Set.mem_univ_pi] using h
    have hj := hall j
    rw [hm, if_pos hj]
  · rw [if_neg h, HMC.gather_options_none]
    have hn : ¬ ∀ j, rawBatchPairs x j ∈ HMC.allGaussianSuccess d t := by
      simpa [rawBatchSuccess, batchSuccessEvent, Set.mem_univ_pi] using h
    push_neg at hn
    obtain ⟨j,hj⟩ := hn
    exact ⟨j, by rw [hm, if_neg hj]⟩

theorem raw_batch_ideal_ae (n d t : Nat) : ∀ᵐ x ∂rawBatchLaw n d t,
    idealGeneratedBatch (rawBatchDraws x) =
      if x ∈ rawBatchSuccess n d t then some (rawBatchValues x) else none := by
  filter_upwards [raw_batch_valid_ae n d t] with x hx
  exact raw_batch_ideal_eq x hx

end AxiomInfer.Variational

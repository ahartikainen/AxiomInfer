import AxiomInfer.SMC.RealParticleRun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory
open scoped ENNReal BigOperators

section MeasureLaw
variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- The non-normalized mutation mixture for a fixed arbitrary-state
population. Infinite potentials are excluded by the finite-total
hypothesis of the normalization theorem. -/
noncomputable def weightedMutation (w : Fin n → ℝ≥0∞) (K : Fin n → Measure X) : Measure X :=
  ∑ i,w i • K i

theorem weighted_mutation_lintegral (w : Fin n → ℝ≥0∞) (K : Fin n → Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ y,f y ∂weightedMutation w K = ∑ i,w i * ∫⁻ y,f y ∂K i := by
  simp [weightedMutation,lintegral_finsetSum_measure,smul_eq_mul]

theorem weighted_mutation_mass (w : Fin n → ℝ≥0∞) (K : Fin n → Measure X) [∀ i, IsProbabilityMeasure (K i)] :
    weightedMutation w K Set.univ = ∑ i,w i := by
  simpa using weighted_mutation_lintegral w K (fun _ => 1)

/-- Conditional offspring law, with an arbitrary normalized fallback on
extinction. The extinct evidence is zero, so that fallback has zero
unnormalized contribution. -/
noncomputable def continuousOffspring (w : Fin n → ℝ≥0∞) (K : Fin n → Measure X) (fallback : Measure X) : Measure X :=
  if (∑ i,w i) = 0 then fallback else (∑ i,w i)⁻¹ • weightedMutation w K

theorem continuous_offspring_probability (w : Fin n → ℝ≥0∞) (K : Fin n → Measure X) [∀ i, IsProbabilityMeasure (K i)]
    (fallback : Measure X) [IsProbabilityMeasure fallback] (ht : (∑ i,w i) ≠ ∞) : IsProbabilityMeasure (continuousOffspring w K fallback) := by
  constructor
  by_cases hz : (∑ i,w i) = 0
  · simp [continuousOffspring,hz]
  · rw [continuousOffspring,if_neg hz,Measure.smul_apply,smul_eq_mul,weighted_mutation_mass,ENNReal.inv_mul_cancel hz ht]

noncomputable def empiricalTest (f : X → ℝ≥0∞) (x : Fin n → X) : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ * ∑ i,f (x i)

/-- Joint offspring law for independent draws from the conditional
mixture. The expectation of the empirical test equals the single-lane
expectation; no finiteness of the state's support is assumed. -/
theorem continuous_population_lintegral (hn : 0 < n) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ pop,empiricalTest (n := n) f pop ∂Measure.pi (fun _ : Fin n => ν) = ∫⁻ y,f y ∂ν := by
  have hm (i : Fin n) : Measurable (fun pop : Fin n → X => f (pop i)) := hf.comp (measurable_pi_apply i)
  have hs : Measurable (fun pop : Fin n → X => ∑ i,f (pop i)) := Finset.measurable_sum _ fun i _ => hm i
  unfold empiricalTest
  rw [lintegral_const_mul _ hs,lintegral_finsetSum _ (fun i _ => hm i)]
  have hEval (i : Fin n) : (∫⁻ pop : Fin n → X,f (pop i) ∂Measure.pi (fun _ : Fin n => ν)) = ∫⁻ y,f y ∂ν :=
    (measurePreserving_eval (fun _ : Fin n => ν) i).lintegral_comp hf
  simp_rw [hEval,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp),one_mul]

/-- Continuous-state Feynman-Kac one-step identity, including extinction.
The measure of the offspring population is the ACTUAL independent
product of normalized mutation mixtures; no abstract expectation
identity is postulated. -/
theorem continuous_stage_project (hn : 0 < n) (w : Fin n → ℝ≥0∞) (K : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (K i)] (fallback : Measure X) [IsProbabilityMeasure fallback]
    (ht : (∑ i,w i) ≠ ∞) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ((∑ i,w i)*(n : ℝ≥0∞)⁻¹) * (∫⁻ pop,empiricalTest (n := n) f pop ∂Measure.pi (fun _ : Fin n => continuousOffspring w K fallback)) =
      (n : ℝ≥0∞)⁻¹ * ∑ i,w i*(∫⁻ y,f y ∂K i) := by
  letI := continuous_offspring_probability w K fallback ht
  rw [continuous_population_lintegral hn _ f hf]
  by_cases hz : (∑ i,w i) = 0
  · have hw (i : Fin n) : w i = 0 := le_antisymm (hz ▸ Finset.single_le_sum (f := w) (fun j _ => zero_le) (Finset.mem_univ i)) zero_le
    simp [hz,hw]
  · rw [continuousOffspring,if_neg hz,lintegral_smul_measure,smul_eq_mul,weighted_mutation_lintegral]
    calc
      _ = (n : ℝ≥0∞)⁻¹ * ((∑ i,w i)*(∑ i,w i)⁻¹) * (∑ i,w i*(∫⁻ y,f y ∂K i)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hz ht,mul_one]

end MeasureLaw

section NumericalStep
variable {B X : Type*} {n : Nat}

/-- The mutation receives both the output lane and its selected ancestor;
this makes random streams independent of execution order. On numerical
failure the whole stage is unresolved. Genuine extinction is distinct. -/
def continuousStageBox (p : Nat) (w u : Fin n → RatInterval) (mutate : Fin n → Fin n → Option B) :
    Option (Option ((Fin n → B) × RatInterval)) :=
  (AxiomInfer.Variational.boxMean p n w).bind (fun (factor : RatInterval) =>
    match weightStatus factor with
    | .extinct => some none
    | .unresolved => none
    | .positive =>
      (HMC.gatherOptions (fun j => boxFiniteSelect p w (u j))).bind (fun (ancestors : Fin n → Fin n) =>
        (HMC.gatherOptions (fun j => mutate j (ancestors j))).map (fun offspring => some (offspring,factor))))

theorem continuous_stage_box_success (p : Nat) (w u : Fin n → RatInterval) (wr ur : Fin n → ℝ)
    (hw : ∀ i, Contains (w i).real (wr i)) (hn : ∀ i, 0 ≤ wr i) (hu : ∀ i, Contains (u i).real (ur i))
    (mutate : Fin n → Fin n → Option B) (ideal : Fin n → Fin n → X) (R : B → X → Prop)
    (hm : ∀ j i b, mutate j i = some b → R b (ideal j i)) (out : (Fin n → B) × RatInterval)
    (ho : continuousStageBox p w u mutate = some (some out)) :
    0 < (∑ i,wr i)/(n : ℝ) ∧ Contains out.2.real ((∑ i,wr i)/(n : ℝ)) ∧
      ∃ ancestors : Fin n → Fin n, ∀ j, idealFiniteSelect wr (ur j) = some (ancestors j) ∧ R (out.1 j) (ideal j (ancestors j)) := by
  unfold continuousStageBox at ho
  cases hf : AxiomInfer.Variational.boxMean p n w with
  | none => simp [hf] at ho
  | some factor =>
    have hfr := AxiomInfer.Variational.box_mean_sound p n w wr hw factor hf
    simp only [hf,Option.bind_some] at ho
    cases hst : weightStatus factor with
    | extinct => simp [hst] at ho
    | unresolved => simp [hst] at ho
    | positive =>
      have hp := weight_status_positive factor _ hfr hst
      cases ha : HMC.gatherOptions (fun j => boxFiniteSelect p w (u j)) with
      | none => simp [hst,ha] at ho
      | some ancestors =>
        simp only [hst,ha,Option.bind_some] at ho
        cases hb : HMC.gatherOptions (fun j => mutate j (ancestors j)) with
        | none => simp [hb] at ho
        | some pop =>
          simp [hb] at ho
          rw [← ho]
          exact ⟨hp,hfr,ancestors,fun j => ⟨box_finite_select_sound p w wr hw hn (u j) (ur j) (hu j) _ ((HMC.gather_options_some _ ancestors).mp ha j),
            hm j (ancestors j) (pop j) ((HMC.gather_options_some _ pop).mp hb j)⟩⟩

theorem continuous_stage_box_extinction (p : Nat) (w u : Fin n → RatInterval) (wr : Fin n → ℝ)
    (hw : ∀ i, Contains (w i).real (wr i)) (hn : ∀ i, 0 ≤ wr i)
    (mutate : Fin n → Fin n → Option B) (ho : continuousStageBox p w u mutate = some none) : (∑ i,wr i)/(n : ℝ) = 0 := by
  unfold continuousStageBox at ho
  cases hf : AxiomInfer.Variational.boxMean p n w with
  | none => simp [hf] at ho
  | some factor =>
    have hfr := AxiomInfer.Variational.box_mean_sound p n w wr hw factor hf
    simp only [hf,Option.bind_some] at ho
    cases hst : weightStatus factor with
    | extinct => exact weight_status_extinct factor _ hfr (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity)) hst
    | unresolved => simp [hst] at ho
    | positive =>
      cases ha : HMC.gatherOptions (fun j => boxFiniteSelect p w (u j)) with
      | none => simp [hst,ha] at ho
      | some a => cases hb : HMC.gatherOptions (fun j => mutate j (a j)) <;> simp [hst,ha,hb] at ho

end NumericalStep
end AxiomInfer.SMC

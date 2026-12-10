import AxiomInfer.SMC.AdaptiveNumericalRun

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set unitInterval Filter
open scoped ENNReal BigOperators Topology

variable {X B : Type*} [MeasurableSpace X] {n : Nat}

/-- The monitor may differ from either executed potential. Its threshold
policy is measurable in the incoming state and independent of the new tape.
This does not assert continuation compatibility of an arbitrary ESS policy. -/
def essChoiceSet (threshold : ℚ) (w : X → ℝ) : Set (ScaledPopulation X n) :=
  {y | essBelow threshold (fun i => w (y.2 i))}

theorem ess_choice_measurable (threshold : ℚ) (w : X → ℝ) (hw : Measurable w) :
    MeasurableSet (essChoiceSet (n := n) threshold w) := by
  have hm (i : Fin n) : Measurable (fun y : ScaledPopulation X n => w (y.2 i)) :=
    hw.comp ((measurable_pi_apply i).comp measurable_snd)
  have hs : Measurable (fun y : ScaledPopulation X n => ∑ i,w (y.2 i)) :=
    Finset.measurable_sum _ fun i _ => hm i
  have hsq : Measurable (fun y : ScaledPopulation X n => ∑ i,w (y.2 i)*w (y.2 i)) :=
    Finset.measurable_sum _ fun i _ => (hm i).mul (hm i)
  exact measurableSet_lt (hs.mul hs) (measurable_const.mul hsq)

def essTapeStage (reference : TapeStage X) (alternative : Option (TapeStage X))
    (threshold : ℚ) (w : X → ℝ) (hw : Measurable w) : AdaptiveTapeStage X n :=
  ⟨reference,alternative,essChoiceSet threshold w,ess_choice_measurable threshold w hw⟩

def essNumericalStage (p : Nat) (reference : ContinuousBoxInput B n)
    (alternative : Option (ContinuousBoxInput B n)) (threshold : ℚ)
    (weights : (Fin n → B) → Fin n → RatInterval) : AdaptiveBoxStage B n :=
  ⟨fun a => essBoxChoice p n threshold (weights a.1),reference,alternative⟩

/-- The nonempty closed-open source domain is valid in every ancestor lane
almost surely under the actual independent population-tape measure. -/
theorem population_tape_valid_ae (n : Nat) : ∀ᵐ r ∂populationTapeLaw n, ∀ j, (r j).1 ∈ Ico (0 : ℝ) 1 := by
  have hu : ∀ᵐ u ∂resamplingUniform, u ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have hl : ∀ᵐ r ∂laneTapeLaw, r.1 ∈ Ico (0 : ℝ) 1 :=
    (measurePreserving_fst (μ := resamplingUniform) (ν := (volume : Measure I))).quasiMeasurePreserving.ae hu
  exact ae_all_iff.2 (fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => laneTapeLaw) (i := j)).eventually hl)

/-- A concrete compatible adaptive policy: an ESS-monitored genuine skip
of a unit-weight identity-mutation resampling stage preserves every
measurable continuation test, regardless of the diagnostic monitor. -/
theorem ess_unit_identity_skip_compatible (reference : TapeStage X) (threshold : ℚ)
    (w : X → ℝ) (hw : Measurable w) (hunit : ∀ x, reference.stage.potential x = 1)
    (hid : reference.stage.mutation = Kernel.id) (f : X → ℝ≥0∞) (hf : Measurable f) :
    AdaptiveCompatible ((essTapeStage (n := n) reference none threshold w hw).spec) f := by
  apply adaptive_compatible_of_pointwise
  intro x
  simp [essTapeStage,AdaptiveTapeStage.spec,optionalTest,fkTest,hunit,hid,Kernel.lintegral_id' hf]

/-- An executable ESS decision is linked to exactly the measurable
choice set used in the mathematical adaptive kernel. -/
theorem ess_adaptive_refines (p : Nat) (R : B → X → Prop)
    (reference : ContinuousBoxInput B n) (alternative : Option (ContinuousBoxInput B n))
    (t : TapeStage X) (alt : Option (TapeStage X)) (r : PopulationTape n)
    (threshold : ℚ) (w : X → ℝ) (hw : Measurable w) (weights : (Fin n → B) → Fin n → RatInterval)
    (hr : ∀ j, (r j).1 ∈ Ico 0 1)
    (href : ContinuousInputRefines R reference (exactTapeInput t.stage t.mutate r))
    (halt : OptionalBoxRefines R alternative alt r)
    (hweights : ∀ (a : Fin n → B) (x : Fin n → X), (∀ i, R (a i) (x i)) → ∀ i, Contains (weights a i).real (w (x i))) :
    AdaptiveBoxRefines R (essNumericalStage p reference alternative threshold weights) (essTapeStage t alt threshold w hw,r) := by
  refine ⟨hr,href,halt,?_⟩
  intro a y hy c hc
  exact ess_box_choice_sound p n threshold (weights a.1) (fun i => w (y.2 i)) (hweights a.1 y.2 hy.1) c hc

/-- A trace supplies eventual branch decisions and selected-stage
results on the actual evolving boxes. In particular skipped stages
require no potential, resampling, or mutation computation. -/
inductive AdaptiveResolutionTrace {B : Type*} {n : Nat} :
    List (Nat → AdaptiveBoxStage B n) → (Nat → ContinuousBoxState B n) →
      (Nat → Option (ContinuousBoxState B n)) → Prop
  | done (a : Nat → ContinuousBoxState B n) : AdaptiveResolutionTrace [] a (fun p => some (a p))
  | extinct (b : Nat → AdaptiveBoxStage B n) (bs : List (Nat → AdaptiveBoxStage B n))
      (a : Nat → ContinuousBoxState B n)
      (h : ∀ᶠ p in atTop, adaptiveBoxUpdate p (b p) (a p) = some none) :
      AdaptiveResolutionTrace (b::bs) a (fun _ => none)
  | step (b : Nat → AdaptiveBoxStage B n) (bs : List (Nat → AdaptiveBoxStage B n))
      (a next : Nat → ContinuousBoxState B n) (out : Nat → Option (ContinuousBoxState B n))
      (h : ∀ᶠ p in atTop, adaptiveBoxUpdate p (b p) (a p) = some (some (next p)))
      (tail : AdaptiveResolutionTrace bs next out) : AdaptiveResolutionTrace (b::bs) a out

theorem adaptive_reference_eventually (b : Nat → AdaptiveBoxStage B n) (a : Nat → ContinuousBoxState B n)
    (out : Nat → Option (ContinuousBoxState B n))
    (hc : ∀ᶠ p in atTop, (b p).choose (a p) = some false)
    (hu : ∀ᶠ p in atTop, continuousBoxUpdate p (b p).reference (a p) = some (out p)) :
    ∀ᶠ p in atTop, adaptiveBoxUpdate p (b p) (a p) = some (out p) := by
  filter_upwards [hc,hu] with p hp h
  simpa [adaptiveBoxUpdate,hp] using h

theorem adaptive_alternative_eventually (b : Nat → AdaptiveBoxStage B n) (a : Nat → ContinuousBoxState B n)
    (out : Nat → Option (ContinuousBoxState B n))
    (hc : ∀ᶠ p in atTop, (b p).choose (a p) = some true)
    (hu : ∀ᶠ p in atTop, optionalBoxUpdate p (b p).alternative (a p) = some (out p)) :
    ∀ᶠ p in atTop, adaptiveBoxUpdate p (b p) (a p) = some (out p) := by
  filter_upwards [hc,hu] with p hp h
  simpa [adaptiveBoxUpdate,hp] using h

theorem adaptive_skip_eventually (b : Nat → AdaptiveBoxStage B n) (a : Nat → ContinuousBoxState B n)
    (hc : ∀ᶠ p in atTop, (b p).choose (a p) = some true)
    (hs : ∀ᶠ p in atTop, (b p).alternative = none) :
    ∀ᶠ p in atTop, adaptiveBoxUpdate p (b p) (a p) = some (some (a p)) := by
  apply adaptive_alternative_eventually b a (fun p => some (a p)) hc
  filter_upwards [hs] with p hp
  simp [optionalBoxUpdate,hp]

theorem adaptive_run_eventually (bs : List (Nat → AdaptiveBoxStage B n))
    (a : Nat → ContinuousBoxState B n) (out : Nat → Option (ContinuousBoxState B n))
    (h : AdaptiveResolutionTrace bs a out) :
    ∀ᶠ p in atTop, adaptiveBoxRun p (bs.map (fun b => b p)) (a p) = some (out p) := by
  induction h with
  | done a => exact Filter.Eventually.of_forall (fun _ => rfl)
  | extinct b bs a h =>
    filter_upwards [h] with p hp
    simp [adaptiveBoxRun,hp]
  | step b bs a next out h tail ih =>
    filter_upwards [h,ih] with p hp ht
    simpa [adaptiveBoxRun,hp] using ht

theorem adaptive_precision_finite (bs : List (Nat → AdaptiveBoxStage B n))
    (a : Nat → ContinuousBoxState B n) (out : Nat → Option (ContinuousBoxState B n))
    (h : AdaptiveResolutionTrace bs a out) :
    ∃ k p v, adaptivePrecisionRun bs a (List.range (k+1)) = some (p,v) := by
  obtain ⟨k,hk⟩ := (adaptive_run_eventually bs a out h).exists
  cases hs : adaptivePrecisionRun bs a (List.range (k+1)) with
  | none =>
    have he := (adaptive_precision_none bs a _).mp hs k (List.mem_range.mpr (Nat.lt_succ_self _))
    simp [he] at hk
  | some pv => exact ⟨k,pv.1,pv.2,hs⟩

/-- If the finite trace eventually resolves and all attempted precisions
are sound on the original tape, a certified evidence enclosure is found. -/
theorem adaptive_precision_finite_sound (R : B → X → Prop) (fallback : Fin n)
    (bs : List (Nat → AdaptiveBoxStage B n)) (a : Nat → ContinuousBoxState B n)
    (ds : List (AdaptiveDraw X n)) (y : ScaledPopulation X n)
    (out : Nat → Option (ContinuousBoxState B n)) (ht : AdaptiveResolutionTrace bs a out)
    (h : ∀ p, List.Forall₂ (AdaptiveBoxRefines R) (bs.map (fun b => b p)) ds ∧ ScaledBoxRefines R (a p) y) :
    ∃ k p v, adaptivePrecisionRun bs a (List.range (k+1)) = some (p,v) ∧
      Contains (boxEvidence v).real (adaptiveTapeReplay fallback ds y).1.toReal := by
  obtain ⟨k,p,v,hv⟩ := adaptive_precision_finite bs a out ht
  exact ⟨k,p,v,hv,adaptive_box_evidence_sound R v _ (adaptive_precision_sound R fallback bs a ds y _ p v (fun q _ => h q) hv)⟩

end AxiomInfer.SMC

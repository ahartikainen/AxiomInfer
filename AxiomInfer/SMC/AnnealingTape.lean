import AxiomInfer.SMC.AnnealingTarget
import AxiomInfer.SMC.BootstrapTape

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set unitInterval Filter
open scoped ENNReal BigOperators Topology

variable {X B : Type*} [MeasurableSpace X] {n : Nat}

/-- The pilot must have positive total base weight. In particular, an
empty or all-zero pilot is not a successful ESS decision. -/
def guardedAnnealPlan (p n K : Nat) (threshold : ℚ) (b : Fin n → RatInterval) : Option (Option (List Nat)) :=
  match strictBoxChoice (RatInterval.point 0) (vectorSum p n b) with
  | none => none
  | some false => some none
  | some true => annealPilotPlan p n K threshold b

theorem guarded_anneal_plan_sound (p n K : Nat) (threshold : ℚ) (b : Fin n → RatInterval) (w : Fin n → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (plan : List Nat)
    (h : guardedAnnealPlan p n K threshold b = some (some plan)) :
    0 < ∑ i,w i ∧ ∃ d, idealAnnealChoose threshold w (annealCandidates K) = some d ∧
      0 < d ∧ d ≤ K ∧ ¬ essBelow threshold (fun i => w i^d) ∧
      plan = annealPartition K d ∧ plan.sum = K ∧ (∀ k ∈ plan, 0 < k ∧ k ≤ d) := by
  cases hc : strictBoxChoice (RatInterval.point 0) (vectorSum p n b) with
  | none => simp [guardedAnnealPlan,hc] at h
  | some c =>
    cases c with
    | false => simp [guardedAnnealPlan,hc] at h
    | true =>
      have hp := (strict_box_choice_sound _ _ 0 _ (by simpa using rat_point_sound 0)
        (vector_sum_sound p n b w hb) true hc).mp rfl
      exact ⟨hp,anneal_pilot_plan_sound p n K threshold b w hb plan (by simpa [guardedAnnealPlan,hc] using h)⟩

/-- Retry only the pilot arithmetic. A certified lack of an admissible
schedule is not retried as if it were an unresolved comparison. -/
def annealPilotPrecision (n K : Nat) (threshold : ℚ) (b : Nat → Fin n → RatInterval) (ps : List Nat) :
    Option (Nat × Option (List Nat)) :=
  ps.findSome? (fun p => (guardedAnnealPlan p n K threshold (b p)).map (fun v => (p,v)))

theorem anneal_pilot_precision_witness (n K : Nat) (threshold : ℚ) (b : Nat → Fin n → RatInterval) (ps : List Nat)
    (p : Nat) (plan : Option (List Nat)) (h : annealPilotPrecision n K threshold b ps = some (p,plan)) :
    p ∈ ps ∧ guardedAnnealPlan p n K threshold (b p) = some plan := by
  induction ps with
  | nil => simp [annealPilotPrecision] at h
  | cons q qs ih =>
    cases hc : guardedAnnealPlan q n K threshold (b q) with
    | none =>
      obtain ⟨hm,hv⟩ := ih (by simpa [annealPilotPrecision,List.findSome?,hc] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩
    | some v =>
      obtain ⟨rfl,rfl⟩ : q = p ∧ v = plan := by simpa [annealPilotPrecision,List.findSome?,hc] using h
      exact ⟨List.mem_cons_self,hc⟩

theorem anneal_pilot_precision_sound (n K : Nat) (threshold : ℚ) (b : Nat → Fin n → RatInterval) (ps : List Nat)
    (w : Fin n → ℝ) (hb : ∀ p ∈ ps, ∀ i, Contains (b p i).real (w i))
    (p : Nat) (plan : List Nat) (h : annealPilotPrecision n K threshold b ps = some (p,some plan)) :
    ∃ d, idealAnnealChoose threshold w (annealCandidates K) = some d ∧ plan = annealPartition K d ∧ plan.sum = K := by
  obtain ⟨hm,hp⟩ := anneal_pilot_precision_witness n K threshold b ps p (some plan) h
  obtain ⟨_,d,he,_,_,_,hplan,hsum,_⟩ := guarded_anneal_plan_sound p n K threshold (b p) w (hb p hm) plan hp
  exact ⟨d,he,hplan,hsum⟩

/-- The production stage uses a mutation realization at the NEW grid
index. Its law must be supplied for each temperature. -/
structure AnnealingTapeFamily (X : Type*) [MeasurableSpace X] (prior : Measure X) where
  family : AnnealingFamily X prior
  mutate : Nat → X → I → X
  measurableMutate : ∀ k, Measurable (Function.uncurry (mutate k))
  mutationLaw : ∀ k x, volume.map (mutate k x) = family.mutation k x
  zeroDraw : I → X
  measurableZero : Measurable zeroDraw
  zeroLaw : volume.map zeroDraw = family.fallback

noncomputable def AnnealingTapeFamily.stage {prior : Measure X} (a : AnnealingTapeFamily X prior) (k d : Nat) : TapeStage X :=
  ⟨annealStage a.family k d,a.mutate (k+d),a.measurableMutate (k+d),a.mutationLaw (k+d),a.zeroDraw,a.measurableZero,a.zeroLaw⟩

noncomputable def annealTapeSchedule {prior : Measure X} (a : AnnealingTapeFamily X prior) : Nat → List Nat → List (TapeStage X)
  | _,[] => []
  | k,d::ds => a.stage k d :: annealTapeSchedule a (k+d) ds

theorem anneal_tape_schedule_spec {prior : Measure X} (a : AnnealingTapeFamily X prior) (k : Nat) (ds : List Nat) :
    (annealTapeSchedule a k ds).map TapeStage.stage = annealSchedule a.family k ds := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => simp [annealTapeSchedule,annealSchedule,AnnealingTapeFamily.stage,ih]

noncomputable def annealFixedTape {prior : Measure X} (a : AnnealingTapeFamily X prior) (ds : List Nat) : List (AdaptiveTapeStage X n) :=
  (annealTapeSchedule a 0 ds).map fixedTapeStage

/-- Conditional on the frozen pilot schedule, the independent product
source drives exactly the ideal production population law. -/
theorem anneal_raw_law {prior : Measure X} (a : AnnealingTapeFamily X prior) (ds : List Nat)
    (fallback : Fin n) (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    let ts := annealFixedTape (n := n) a ds
    (law.prod (adaptiveRawLaw n ts.length)).map (fun r => adaptiveTapeReplay fallback (adaptiveRawDraws ts r.2) r.1) =
      continuousRun (annealSchedule a.family 0 ds) law := by
  dsimp only
  rw [adaptive_raw_kernel_law,annealFixedTape,List.map_map]
  exact (fixed_tape_run_law (annealTapeSchedule a 0 ds) law).trans
    (congrArg (fun ts => continuousRun ts law) (anneal_tape_schedule_spec a 0 ds))

/-- The numerical weight oracle is for the base density only. Each
stage exponentiates that enclosure by its actual integer jump. -/
def annealBoxInput (d : Nat) (b : ContinuousBoxInput B n) : ContinuousBoxInput B n :=
  ⟨fun pop i => annealPowerBox (b.weights pop i) d,b.uniforms,b.mutate⟩

theorem anneal_box_input_sound {prior : Measure X} (a : AnnealingTapeFamily X prior) (k d : Nat)
    (R : B → X → Prop) (b : ContinuousBoxInput B n) (r : PopulationTape n)
    (hw : ∀ (pop : Fin n → B) (x : Fin n → X), (∀ i, R (pop i) (x i)) →
      ∀ i, Contains (b.weights pop i).real (a.family.base (x i)).toReal)
    (hu : ∀ i, Contains (b.uniforms i).real (r i).1)
    (hm : ∀ (pop : Fin n → B) (x : Fin n → X), (∀ i, R (pop i) (x i)) → ∀ j i out,
      b.mutate pop j i = some out → R out (a.mutate (k+d) (x i) (r j).2)) :
    ContinuousInputRefines R (annealBoxInput d b) (exactTapeInput (a.stage k d).stage (a.stage k d).mutate r) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg,?_,hu,hm⟩
  intro pop x h i
  change Contains (annealPowerBox (b.weights pop i) d).real ((a.family.base (x i))^d).toReal
  rw [ENNReal.toReal_pow]
  exact anneal_power_sound _ _ (hw pop x h i) d

def annealBoxSchedule (b : Nat → Nat → Nat → ContinuousBoxInput B n) : Nat → List Nat → List (Nat → AdaptiveBoxStage B n)
  | _,[] => []
  | k,d::ds => (fun p => fixedFilterBox (annealBoxInput d (b p k d))) :: annealBoxSchedule b (k+d) ds

def annealProductionPrecision (b : Nat → Nat → Nat → ContinuousBoxInput B n) (ds : List Nat)
    (init : Nat → ContinuousBoxState B n) (ps : List Nat) : Option (Nat × Option (ContinuousBoxState B n)) :=
  adaptivePrecisionRun (annealBoxSchedule b 0 ds) init ps

/-- All attempted precisions replay the SAME selected grid schedule and
production tape. The pilot cannot be recalculated from the production
population. No result is returned for unresolved production arithmetic. -/
theorem anneal_production_precision_sound {prior : Measure X} (a : AnnealingTapeFamily X prior) (ds : List Nat)
    (R : B → X → Prop) (fallback : Fin n)
    (r : AdaptiveRawTape n (annealFixedTape (n := n) a ds).length)
    (b : Nat → Nat → Nat → ContinuousBoxInput B n) (init : Nat → ContinuousBoxState B n)
    (y : ScaledPopulation X n) (ps : List Nat) (p : Nat) (out : Option (ContinuousBoxState B n))
    (h : ∀ q ∈ ps, List.Forall₂ (AdaptiveBoxRefines R)
      ((annealBoxSchedule b 0 ds).map (fun s => s q)) (adaptiveRawDraws (annealFixedTape a ds) r) ∧ ScaledBoxRefines R (init q) y)
    (ho : annealProductionPrecision b ds init ps = some (p,out)) :
    AdaptiveResultRefines R out (adaptiveTapeReplay fallback (adaptiveRawDraws (annealFixedTape a ds) r) y) :=
  adaptive_precision_sound R fallback _ init _ y ps p out h ho

/-- Strict positive pilot mass and non-tied grid comparisons imply
that a finite precision attempt eventually returns a certified answer
(possibly no admissible plan). This does not claim existence of a jump. -/
theorem guarded_anneal_plan_eventually (n K : Nat) (threshold : ℚ)
    (b : Nat → Fin n → RatInterval) (w : Fin n → ℝ)
    (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i)) (hp : 0 < ∑ i,w i)
    (ht : ∀ k ∈ annealCandidates K, (∑ i,w i^k)*(∑ i,w i^k) ≠ (threshold : ℝ)*(∑ i,w i^k*w i^k)) :
    ∀ᶠ p in atTop, (guardedAnnealPlan p n K threshold (b p)).isSome = true := by
  have hz : ResamplingTightens (fun _ => RatInterval.point 0) 0 := by
    simp [ResamplingTightens,RatInterval.point]
  have he := strict_box_choice_eventually_true _ _ _ _ hz (vector_sum_tightens n b w hb) hp
  filter_upwards [he,anneal_choose_eventually n threshold b w hb (annealCandidates K) ht] with p h₁ h₂
  simp [guardedAnnealPlan,h₁,annealPilotPlan,h₂]

/-- The actual certified pilot output, not merely an assumed schedule,
targets the terminal measure in an independent production run. -/
theorem certified_anneal_plan_unbiased {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (hn : 0 < n) (m K : Nat) (threshold : ℚ)
    (b : Nat → Fin m → RatInterval) (ps : List Nat) (w : Fin m → ℝ)
    (hb : ∀ p ∈ ps, ∀ i, Contains (b p i).real (w i)) (p : Nat) (plan : List Nat)
    (h : annealPilotPrecision m K threshold b ps = some (p,some plan))
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ScaledPopulation X n, scaledTest f y ∂continuousRun (annealSchedule a 0 plan) (initialPopulation prior) =
      ∫⁻ x, f x ∂temperedMeasure a K := by
  obtain ⟨_,_,_,hsum⟩ := anneal_pilot_precision_sound m K threshold b ps w hb p plan h
  rw [anneal_schedule_unbiased a hn plan f hf,hsum]

theorem anneal_production_precision_finite {prior : Measure X} (a : AnnealingTapeFamily X prior) (ds : List Nat)
    (R : B → X → Prop) (fallback : Fin n)
    (r : AdaptiveRawTape n (annealFixedTape (n := n) a ds).length)
    (b : Nat → Nat → Nat → ContinuousBoxInput B n) (init : Nat → ContinuousBoxState B n)
    (y : ScaledPopulation X n) (out : Nat → Option (ContinuousBoxState B n))
    (ht : AdaptiveResolutionTrace (annealBoxSchedule b 0 ds) init out)
    (h : ∀ q, List.Forall₂ (AdaptiveBoxRefines R)
      ((annealBoxSchedule b 0 ds).map (fun s => s q)) (adaptiveRawDraws (annealFixedTape a ds) r) ∧ ScaledBoxRefines R (init q) y) :
    ∃ k p v, annealProductionPrecision b ds init (List.range (k+1)) = some (p,v) ∧
      Contains (boxEvidence v).real (adaptiveTapeReplay fallback (adaptiveRawDraws (annealFixedTape a ds) r) y).1.toReal :=
  adaptive_precision_finite_sound R fallback _ init _ y out ht h

end AxiomInfer.SMC

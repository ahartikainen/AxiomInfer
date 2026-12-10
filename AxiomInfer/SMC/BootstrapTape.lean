import AxiomInfer.SMC.BootstrapFilter
import AxiomInfer.SMC.AdaptiveRawTape

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

variable {X B : Type*} [MeasurableSpace X] {n : Nat}

/-- A supplied measurable realization of the hidden-state transition.
The mutation is independent of the categorical resampling lane. -/
structure BootstrapTapeLink (X : Type*) [MeasurableSpace X] where
  link : BootstrapLink X
  propagate : X → I → X
  measurablePropagate : Measurable (Function.uncurry propagate)
  propagationLaw : ∀ x, volume.map (propagate x) = link.transition x

structure BootstrapFallback (X : Type*) [MeasurableSpace X] where
  law : Measure X
  probabilityLaw : IsProbabilityMeasure law
  draw : I → X
  measurableDraw : Measurable draw
  drawLaw : volume.map draw = law

def BootstrapTapeLink.tapeStage (s : BootstrapTapeLink X) (z : BootstrapFallback X) : TapeStage X :=
  ⟨s.link.stage z.law z.probabilityLaw,s.propagate,s.measurablePropagate,s.propagationLaw,
    z.draw,z.measurableDraw,z.drawLaw⟩

/-- Final resampling uses no propagation random variate: the selected
ancestor is returned unchanged. -/
noncomputable def terminalFilterTape (g : ObservationPotential X) (z : BootstrapFallback X) : TapeStage X where
  stage := terminalFilterStage g z.law z.probabilityLaw
  mutate := fun x _ => x
  measurableMutate := measurable_fst
  mutationLaw := by
    intro x
    change volume.map (fun _ : I => x) = Kernel.id x
    rw [Measure.map_const,Kernel.id_apply,measure_univ,one_smul]
  zeroDraw := z.draw
  measurableZero := z.measurableDraw
  zeroLaw := z.drawLaw

def fixedTapeStage (t : TapeStage X) : AdaptiveTapeStage X n :=
  ⟨t,none,∅,MeasurableSet.empty⟩

noncomputable def bootstrapTapeSchedule (ss : List (BootstrapTapeLink X)) (g : ObservationPotential X)
    (z : BootstrapFallback X) : List (AdaptiveTapeStage X n) :=
  (ss.map (fun s => fixedTapeStage (s.tapeStage z))) ++ [fixedTapeStage (terminalFilterTape g z)]

theorem fixed_tape_kernel (t : TapeStage X) (x : ScaledPopulation X n) :
    adaptiveKernel (fixedTapeStage t : AdaptiveTapeStage X n).spec x = scaledKernel t.stage x := by
  rw [adaptive_kernel_apply]
  simp [fixedTapeStage,AdaptiveTapeStage.spec]

theorem fixed_tape_run_law (ts : List (TapeStage X)) (law : Measure (ScaledPopulation X n)) :
    adaptiveRun (ts.map (fun t => (fixedTapeStage t : AdaptiveTapeStage X n).spec)) law =
      continuousRun (ts.map TapeStage.stage) law := by
  induction ts generalizing law with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,adaptiveRun,continuousRun]
    rw [show adaptiveKernel (fixedTapeStage t : AdaptiveTapeStage X n).spec = scaledKernel t.stage from
      Kernel.ext fun x => fixed_tape_kernel t x]
    exact ih _

theorem bootstrap_tape_schedule_spec (ss : List (BootstrapTapeLink X)) (g : ObservationPotential X)
    (z : BootstrapFallback X) (law : Measure (ScaledPopulation X n)) :
    adaptiveRun ((bootstrapTapeSchedule (n := n) ss g z).map AdaptiveTapeStage.spec) law =
      continuousRun (bootstrapSchedule (ss.map BootstrapTapeLink.link) g z.law z.probabilityLaw) law := by
  let ts := (ss.map (fun s => s.tapeStage z)) ++ [terminalFilterTape g z]
  have he : bootstrapTapeSchedule (n := n) ss g z = ts.map fixedTapeStage := by
    simp [bootstrapTapeSchedule,ts,List.map_map,Function.comp_def]
  have ht : ts.map TapeStage.stage = bootstrapSchedule (ss.map BootstrapTapeLink.link) g z.law z.probabilityLaw := by
    simp [ts,bootstrapSchedule,BootstrapTapeLink.tapeStage,terminalFilterTape,List.map_map,Function.comp_def]
  rw [he,List.map_map]
  exact (fixed_tape_run_law ts law).trans (congrArg (fun t => continuousRun t law) ht)

/-- A single product tape drives the full bootstrap filter, with the
final weighting stage targeting the same-time posterior. -/
theorem bootstrap_raw_law (ss : List (BootstrapTapeLink X)) (g : ObservationPotential X)
    (z : BootstrapFallback X) (fallback : Fin n) (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    let ts := bootstrapTapeSchedule (n := n) ss g z
    (law.prod (adaptiveRawLaw n ts.length)).map (fun r => adaptiveTapeReplay fallback (adaptiveRawDraws ts r.2) r.1) =
      continuousRun (bootstrapSchedule (ss.map BootstrapTapeLink.link) g z.law z.probabilityLaw) law := by
  dsimp only
  rw [adaptive_raw_kernel_law,bootstrap_tape_schedule_spec]

/-- Terminal numerical resampling copies the selected state enclosure;
there is no supplied mutation implementation to get wrong at this stage. -/
def terminalFilterBox (weights : (Fin n → B) → Fin n → RatInterval) (uniforms : Fin n → RatInterval) : ContinuousBoxInput B n :=
  ⟨weights,uniforms,fun a _ i => some (a i)⟩

theorem terminal_filter_box_refines (R : B → X → Prop) (g : ObservationPotential X) (z : BootstrapFallback X)
    (weights : (Fin n → B) → Fin n → RatInterval) (uniforms : Fin n → RatInterval) (r : PopulationTape n)
    (hw : ∀ (a : Fin n → B) (x : Fin n → X), (∀ i, R (a i) (x i)) → ∀ i, Contains (weights a i).real (g.weight (x i)).toReal)
    (hu : ∀ i, Contains (uniforms i).real (r i).1) :
    ContinuousInputRefines R (terminalFilterBox weights uniforms)
      (exactTapeInput (terminalFilterTape g z).stage (terminalFilterTape g z).mutate r) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg,hw,hu,?_⟩
  intro a x h j i b hb
  change some (a i) = some b at hb
  rw [← Option.some.inj hb]
  exact h i

def fixedFilterBox (b : ContinuousBoxInput B n) : AdaptiveBoxStage B n :=
  ⟨fun _ => some false,b,none⟩

theorem fixed_filter_box_refines (R : B → X → Prop) (b : ContinuousBoxInput B n)
    (t : TapeStage X) (r : PopulationTape n) (hr : ∀ j, (r j).1 ∈ Ico 0 1)
    (h : ContinuousInputRefines R b (exactTapeInput t.stage t.mutate r)) :
    AdaptiveBoxRefines R (fixedFilterBox b) (fixedTapeStage t,r) := by
  refine ⟨hr,h,trivial,?_⟩
  intro a y _ c hc
  change some false = some c at hc
  have hc' : false = c := Option.some.inj hc
  rw [← hc']
  simp [fixedTapeStage]

def bootstrapBoxStages (ss : List (Nat → ContinuousBoxInput B n))
    (weights : Nat → (Fin n → B) → Fin n → RatInterval) (uniforms : Nat → Fin n → RatInterval) :
    List (Nat → AdaptiveBoxStage B n) :=
  ss.map (fun b p => fixedFilterBox (b p)) ++
    [fun p => fixedFilterBox (terminalFilterBox (weights p) (uniforms p))]

def bootstrapBoxPrecision (ss : List (Nat → ContinuousBoxInput B n))
    (weights : Nat → (Fin n → B) → Fin n → RatInterval) (uniforms : Nat → Fin n → RatInterval)
    (a : Nat → ContinuousBoxState B n) (ps : List Nat) : Option (Nat × Option (ContinuousBoxState B n)) :=
  adaptivePrecisionRun (bootstrapBoxStages ss weights uniforms) a ps

/-- The actual precision runner retains the original indexed tape and
refines the same mathematical bootstrap population and its evidence. -/
theorem bootstrap_box_precision_sound (R : B → X → Prop) (ss : List (BootstrapTapeLink X))
    (g : ObservationPotential X) (z : BootstrapFallback X) (fallback : Fin n)
    (r : AdaptiveRawTape n (bootstrapTapeSchedule (n := n) ss g z).length)
    (bs : List (Nat → ContinuousBoxInput B n))
    (weights : Nat → (Fin n → B) → Fin n → RatInterval) (uniforms : Nat → Fin n → RatInterval)
    (a : Nat → ContinuousBoxState B n) (y : ScaledPopulation X n) (ps : List Nat) (p : Nat)
    (out : Option (ContinuousBoxState B n))
    (h : ∀ q ∈ ps, List.Forall₂ (AdaptiveBoxRefines R)
      ((bootstrapBoxStages bs weights uniforms).map (fun b => b q))
      (adaptiveRawDraws (bootstrapTapeSchedule ss g z) r) ∧ ScaledBoxRefines R (a q) y)
    (ho : bootstrapBoxPrecision bs weights uniforms a ps = some (p,out)) :
    AdaptiveResultRefines R out (adaptiveTapeReplay fallback (adaptiveRawDraws (bootstrapTapeSchedule ss g z) r) y) :=
  adaptive_precision_sound R fallback _ a _ y ps p out h ho

/-- Conditional finite-precision resolution: a finite eventual-resolution
trace and sound boxes yield an enclosure of the same raw-tape evidence. -/
theorem bootstrap_box_precision_finite (R : B → X → Prop) (ss : List (BootstrapTapeLink X))
    (g : ObservationPotential X) (z : BootstrapFallback X) (fallback : Fin n)
    (r : AdaptiveRawTape n (bootstrapTapeSchedule (n := n) ss g z).length)
    (bs : List (Nat → ContinuousBoxInput B n))
    (weights : Nat → (Fin n → B) → Fin n → RatInterval) (uniforms : Nat → Fin n → RatInterval)
    (a : Nat → ContinuousBoxState B n) (y : ScaledPopulation X n)
    (out : Nat → Option (ContinuousBoxState B n))
    (ht : AdaptiveResolutionTrace (bootstrapBoxStages bs weights uniforms) a out)
    (h : ∀ q, List.Forall₂ (AdaptiveBoxRefines R)
      ((bootstrapBoxStages bs weights uniforms).map (fun b => b q))
      (adaptiveRawDraws (bootstrapTapeSchedule ss g z) r) ∧ ScaledBoxRefines R (a q) y) :
    ∃ k p v, bootstrapBoxPrecision bs weights uniforms a (List.range (k+1)) = some (p,v) ∧
      Contains (boxEvidence v).real (adaptiveTapeReplay fallback (adaptiveRawDraws (bootstrapTapeSchedule ss g z) r) y).1.toReal :=
  adaptive_precision_finite_sound R fallback _ a _ y out ht h

end AxiomInfer.SMC

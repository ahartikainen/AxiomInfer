import AxiomInfer.SMC.MultistageTape

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

variable {X B : Type*} [MeasurableSpace X] {n : Nat}

/-- The real evidence used by the executable reference is the real
representation of the finite nonnegative measure-theoretic evidence. -/
def ExactScaledRefines (x : ContinuousExactState X n) (y : ScaledPopulation X n) : Prop :=
  x.1 = y.2 ∧ x.2 = y.1.toReal ∧ y.1 ≠ ∞

/-- Once extinction is certified we may discard the irrelevant fallback
population. The ideal scaled estimator has zero evidence forever. -/
def ExtinctScaledRefines (x : Option (ContinuousExactState X n)) (y : ScaledPopulation X n) : Prop :=
  match x with
  | none => y.1 = 0
  | some a => ExactScaledRefines a y

theorem stage_factor_finite (s : ContinuousStage X) (x : Fin n → X) (hn : 0 < n) : stageFactor s x ≠ ∞ := by
  have hsum : (∑ i,s.potential (x i)) ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => s.finitePotential (x i))
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  exact ENNReal.mul_ne_top hsum (by simp [hn'])

theorem stage_factor_real (s : ContinuousStage X) (x : Fin n → X) :
    (stageFactor s x).toReal = (∑ i,tapeWeights s x i)/(n : ℝ) := by
  rw [stageFactor,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun i _ => s.finitePotential (x i))]
  rfl

theorem scaled_tape_zero_absorbing (t : TapeStage X) (fallback : Fin n) (x : ScaledPopulation X n)
    (r : PopulationTape n) (h : x.1 = 0) : (scaledTapeStep t fallback x r).1 = 0 := by
  simp [scaledTapeStep,scaledUpdate,h]

theorem exact_scaled_tape_step (t : TapeStage X) (fallback : Fin n) (x : ContinuousExactState X n)
    (y : ScaledPopulation X n) (hxy : ExactScaledRefines x y) (r : PopulationTape n)
    (hr : ∀ j, (r j).1 ∈ Ico 0 1) :
    ∃ out, continuousExactUpdate (exactTapeInput t.stage t.mutate r) x = some out ∧
      ExtinctScaledRefines out (scaledTapeStep t fallback y r) := by
  obtain ⟨hpop,he,hfin⟩ := hxy
  by_cases hz : (∑ i,t.stage.potential (x.1 i)) = 0
  · have hfactor : stageFactor t.stage x.1 = 0 := by simp [stageFactor,hz]
    have hreal : (∑ i,(t.stage.potential (x.1 i)).toReal)/(n : ℝ) = 0 := by
      simpa [tapeWeights,hfactor] using (stage_factor_real t.stage x.1).symm
    refine ⟨none,by simp [continuousExactUpdate,exactTapeInput,hreal],?_⟩
    simp [ExtinctScaledRefines,scaledTapeStep,scaledUpdate,← hpop,hfactor]
  · refine ⟨some (fun j => tapeOffspring t.stage x.1 fallback t.mutate (r j),x.2*((∑ i,tapeWeights t.stage x.1 i)/(n : ℝ))),?_,?_⟩
    · exact exact_tape_update_positive t.stage t.mutate x.1 x.2 r fallback hz hr
    · refine ⟨?_,?_,?_⟩
      · funext j
        simp [scaledTapeStep,tapeStagePopulation,← hpop,hz]
      · simp only [scaledTapeStep,scaledUpdate,ENNReal.toReal_mul,← hpop,stage_factor_real,he]
      · exact ENNReal.mul_ne_top hfin (stage_factor_finite _ _ (Nat.zero_lt_of_lt fallback.isLt))

abbrev StageDraw (X : Type*) [MeasurableSpace X] (n : Nat) := TapeStage X × PopulationTape n

def ValidStageDraw (a : StageDraw X n) : Prop := ∀ j, (a.2 j).1 ∈ Ico 0 1

noncomputable def stageDrawInputs (stages : List (StageDraw X n)) : List (ContinuousExactInput X n) :=
  stages.map (fun a => exactTapeInput a.1.stage a.1.mutate a.2)

/-- Deterministic replay of the mathematical tape, with the law in tapeRun. -/
noncomputable def scaledTapeReplay (fallback : Fin n) : List (StageDraw X n) → ScaledPopulation X n → ScaledPopulation X n
  | [],y => y
  | a::as,y => scaledTapeReplay fallback as (scaledTapeStep a.1 fallback y a.2)

theorem scaled_tape_replay_zero (fallback : Fin n) (stages : List (StageDraw X n))
    (y : ScaledPopulation X n) (h : y.1 = 0) : (scaledTapeReplay fallback stages y).1 = 0 := by
  induction stages generalizing y with
  | nil => exact h
  | cons a as ih => exact ih _ (scaled_tape_zero_absorbing _ _ _ _ h)

/-- Every valid source tape is an exact executable-reference run. In
particular, failure of real arithmetic is not a mathematical extinction. -/
theorem exact_scaled_tape_replay (fallback : Fin n) (stages : List (StageDraw X n))
    (h : ∀ a ∈ stages, ValidStageDraw a) (x : ContinuousExactState X n) (y : ScaledPopulation X n)
    (hxy : ExactScaledRefines x y) :
    ∃ out, continuousExactRun (stageDrawInputs stages) x = some out ∧
      ExtinctScaledRefines out (scaledTapeReplay fallback stages y) := by
  induction stages generalizing x y with
  | nil => exact ⟨some x,rfl,hxy⟩
  | cons a as ih =>
    obtain ⟨out,ho,hr⟩ := exact_scaled_tape_step a.1 fallback x y hxy a.2 (h a (List.mem_cons_self))
    cases out with
    | none =>
      exact ⟨none,by simp [stageDrawInputs,continuousExactRun,ho],
        scaled_tape_replay_zero fallback as _ hr⟩
    | some next =>
      obtain ⟨v,hv,href⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) next _ hr
      exact ⟨v,by simpa [stageDrawInputs,continuousExactRun,ho] using hv,href⟩

/-- The returned interval evidence (including the extinct sentinel) is a
certified enclosure of the same mathematical estimator. -/
def boxEvidence (a : Option (ContinuousBoxState B n)) : RatInterval :=
  match a with
  | none => RatInterval.point 0
  | some x => x.2

theorem box_evidence_scaled_sound (R : B → X → Prop) (a : Option (ContinuousBoxState B n))
    (x : Option (ContinuousExactState X n)) (y : ScaledPopulation X n)
    (ha : ContinuousResultRefines R a x) (hx : ExtinctScaledRefines x y) :
    Contains (boxEvidence a).real y.1.toReal := by
  cases a <;> cases x <;> simp only [ContinuousResultRefines] at ha
  · change y.1 = 0 at hx
    simpa [boxEvidence,hx] using rat_point_sound 0
  · rw [← hx.2.1]
    exact ha.2

/-- End-to-end numerical refinement of a fixed-stage continuous SMC run
against the exact independent source-tape estimator, not merely a
standalone finite-state or one-stage expectation identity. -/
theorem continuous_tape_run_evidence_sound (p : Nat) (R : B → X → Prop) (fallback : Fin n)
    (stages : List (StageDraw X n)) (valid : ∀ a ∈ stages, ValidStageDraw a)
    (bs : List (ContinuousBoxInput B n)) (h : List.Forall₂ (ContinuousInputRefines R) bs (stageDrawInputs stages))
    (a : ContinuousBoxState B n) (x : ContinuousExactState X n) (y : ScaledPopulation X n)
    (ha : ContinuousStateRefines R a x) (hy : ExactScaledRefines x y)
    (out : Option (ContinuousBoxState B n)) (ho : continuousBoxRun p bs a = some out) :
    Contains (boxEvidence out).real (scaledTapeReplay fallback stages y).1.toReal := by
  obtain ⟨ref,href,hrel⟩ := continuous_box_run_sound p R bs _ h a x ha out ho
  obtain ⟨exactRef,he,hscaled⟩ := exact_scaled_tape_replay fallback stages valid x y hy
  have eq : ref = exactRef := Option.some.inj (href.symm.trans he)
  exact box_evidence_scaled_sound R out ref _ hrel (eq ▸ hscaled)

end AxiomInfer.SMC

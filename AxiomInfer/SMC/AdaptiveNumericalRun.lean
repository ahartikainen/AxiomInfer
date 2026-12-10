import AxiomInfer.SMC.AdaptiveTape
import AxiomInfer.SMC.AdaptiveDecision

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory Set unitInterval Filter
open scoped ENNReal BigOperators Topology

variable {X B : Type*} [MeasurableSpace X] {n : Nat}

/-- A numerical state encloses the population and finite evidence of the
ideal scaled state. The outer option denotes certified extinction. -/
def ScaledBoxRefines (R : B → X → Prop) (a : ContinuousBoxState B n) (y : ScaledPopulation X n) : Prop :=
  (∀ i, R (a.1 i) (y.2 i)) ∧ Contains a.2.real y.1.toReal ∧ y.1 ≠ ∞

def AdaptiveResultRefines (R : B → X → Prop) (a : Option (ContinuousBoxState B n)) (y : ScaledPopulation X n) : Prop :=
  match a with
  | none => y.1 = 0
  | some b => ScaledBoxRefines R b y

theorem box_tape_step_sound (p : Nat) (R : B → X → Prop) (b : ContinuousBoxInput B n)
    (t : TapeStage X) (fallback : Fin n) (r : PopulationTape n) (hr : ∀ j, (r j).1 ∈ Ico 0 1)
    (h : ContinuousInputRefines R b (exactTapeInput t.stage t.mutate r))
    (a : ContinuousBoxState B n) (y : ScaledPopulation X n) (ha : ScaledBoxRefines R a y)
    (out : Option (ContinuousBoxState B n)) (ho : continuousBoxUpdate p b a = some out) :
    AdaptiveResultRefines R out (scaledTapeStep t fallback y r) := by
  let x : ContinuousExactState X n := (y.2,y.1.toReal)
  have hx : ContinuousStateRefines R a x := ⟨ha.1,ha.2.1⟩
  have hy : ExactScaledRefines x y := ⟨rfl,rfl,ha.2.2⟩
  obtain ⟨ref,he,hrel⟩ := continuous_box_update_sound p R b _ h a x hx out ho
  obtain ⟨ref',he',hscaled⟩ := exact_scaled_tape_step t fallback x y hy r hr
  have eq : ref = ref' := Option.some.inj (he.symm.trans he')
  subst ref'
  cases out <;> cases ref <;> simp only [ContinuousResultRefines] at hrel
  · exact hscaled
  · rename_i box exactState
    obtain ⟨hp,hevidence,hfinite⟩ := hscaled
    exact ⟨fun i => hp ▸ hrel.1 i, hevidence ▸ hrel.2,hfinite⟩

/-- The branch is certified before the stage uses any random draws.
`none` is an unresolved choice; it is not a request to skip. -/
structure AdaptiveBoxStage (B : Type*) (n : Nat) where
  choose : ContinuousBoxState B n → Option Bool
  reference : ContinuousBoxInput B n
  alternative : Option (ContinuousBoxInput B n)

def optionalBoxUpdate (p : Nat) (b : Option (ContinuousBoxInput B n)) (a : ContinuousBoxState B n) : Option (Option (ContinuousBoxState B n)) :=
  match b with
  | none => some (some a)
  | some t => continuousBoxUpdate p t a

def adaptiveBoxUpdate (p : Nat) (b : AdaptiveBoxStage B n) (a : ContinuousBoxState B n) : Option (Option (ContinuousBoxState B n)) :=
  match b.choose a with
  | none => none
  | some false => continuousBoxUpdate p b.reference a
  | some true => optionalBoxUpdate p b.alternative a

abbrev AdaptiveDraw (X : Type*) [MeasurableSpace X] (n : Nat) := AdaptiveTapeStage X n × PopulationTape n

def OptionalBoxRefines (R : B → X → Prop) (b : Option (ContinuousBoxInput B n))
    (t : Option (TapeStage X)) (r : PopulationTape n) : Prop :=
  match b,t with
  | none,none => True
  | some b,some t => ContinuousInputRefines R b (exactTapeInput t.stage t.mutate r)
  | _,_ => False

/-- All boxes at an attempted precision must refine the same fixed
mathematical policy and original tape. Both alternatives are linked to
that tape; the policy itself is independent of the current tape. -/
structure AdaptiveBoxRefines (R : B → X → Prop) (b : AdaptiveBoxStage B n) (d : AdaptiveDraw X n) : Prop where
  valid : ∀ j, (d.2 j).1 ∈ Ico 0 1
  reference : ContinuousInputRefines R b.reference (exactTapeInput d.1.reference.stage d.1.reference.mutate d.2)
  alternative : OptionalBoxRefines R b.alternative d.1.alternative d.2
  decision : ∀ a y, ScaledBoxRefines R a y → ∀ c, b.choose a = some c → (c = true ↔ y ∈ d.1.chooseAlternative)

theorem optional_box_update_sound (p : Nat) (R : B → X → Prop) (b : Option (ContinuousBoxInput B n))
    (t : Option (TapeStage X)) (fallback : Fin n) (r : PopulationTape n) (hr : ∀ j, (r j).1 ∈ Ico 0 1)
    (h : OptionalBoxRefines R b t r) (a : ContinuousBoxState B n) (y : ScaledPopulation X n)
    (ha : ScaledBoxRefines R a y) (out : Option (ContinuousBoxState B n))
    (ho : optionalBoxUpdate p b a = some out) : AdaptiveResultRefines R out (optionalTapeStep t fallback y r) := by
  cases b <;> cases t <;> simp only [OptionalBoxRefines] at h
  · have eq : some a = out := Option.some.inj ho
    subst out
    exact ha
  · exact box_tape_step_sound p R _ _ fallback r hr h a y ha out ho

theorem adaptive_box_update_sound (p : Nat) (R : B → X → Prop) (b : AdaptiveBoxStage B n)
    (d : AdaptiveDraw X n) (fallback : Fin n) (h : AdaptiveBoxRefines R b d)
    (a : ContinuousBoxState B n) (y : ScaledPopulation X n) (ha : ScaledBoxRefines R a y)
    (out : Option (ContinuousBoxState B n)) (ho : adaptiveBoxUpdate p b a = some out) :
    AdaptiveResultRefines R out (adaptiveTapeStep d.1 fallback y d.2) := by
  classical
  cases hc : b.choose a with
  | none => simp [adaptiveBoxUpdate,hc] at ho
  | some c =>
    cases c with
    | false =>
      have hn : y ∉ d.1.chooseAlternative := fun hy => Bool.false_ne_true ((h.decision a y ha false hc).mpr hy)
      rw [adaptiveTapeStep,if_neg hn]
      exact box_tape_step_sound p R _ _ fallback d.2 h.valid h.reference a y ha out (by simpa [adaptiveBoxUpdate,hc] using ho)
    | true =>
      have hp := (h.decision a y ha true hc).mp rfl
      rw [adaptiveTapeStep,if_pos hp]
      exact optional_box_update_sound p R _ _ fallback d.2 h.valid h.alternative a y ha out (by simpa [adaptiveBoxUpdate,hc] using ho)

theorem adaptive_tape_zero_absorbing (d : AdaptiveDraw X n) (fallback : Fin n)
    (y : ScaledPopulation X n) (h : y.1 = 0) : (adaptiveTapeStep d.1 fallback y d.2).1 = 0 := by
  classical
  unfold adaptiveTapeStep
  split
  · cases hopt : d.1.alternative with
    | none => simpa [optionalTapeStep,hopt] using h
    | some t => simpa [optionalTapeStep,hopt] using scaled_tape_zero_absorbing t fallback y d.2 h
  · exact scaled_tape_zero_absorbing _ fallback y d.2 h

noncomputable def adaptiveTapeReplay (fallback : Fin n) : List (AdaptiveDraw X n) → ScaledPopulation X n → ScaledPopulation X n
  | [],y => y
  | d::ds,y => adaptiveTapeReplay fallback ds (adaptiveTapeStep d.1 fallback y d.2)

theorem adaptive_tape_replay_zero (fallback : Fin n) (ds : List (AdaptiveDraw X n))
    (y : ScaledPopulation X n) (h : y.1 = 0) : (adaptiveTapeReplay fallback ds y).1 = 0 := by
  induction ds generalizing y with
  | nil => exact h
  | cons d ds ih => exact ih _ (adaptive_tape_zero_absorbing d fallback y h)

def adaptiveBoxRun (p : Nat) : List (AdaptiveBoxStage B n) → ContinuousBoxState B n → Option (Option (ContinuousBoxState B n))
  | [],a => some (some a)
  | b::bs,a => do
    match ← adaptiveBoxUpdate p b a with
    | none => some none
    | some next => adaptiveBoxRun p bs next

/-- Successful complete adaptive numerical runs refine the actual
population-dependent ideal replay, not an ex post fixed schedule. -/
theorem adaptive_box_run_sound (p : Nat) (R : B → X → Prop) (fallback : Fin n)
    (bs : List (AdaptiveBoxStage B n)) (ds : List (AdaptiveDraw X n))
    (h : List.Forall₂ (AdaptiveBoxRefines R) bs ds)
    (a : ContinuousBoxState B n) (y : ScaledPopulation X n) (ha : ScaledBoxRefines R a y)
    (out : Option (ContinuousBoxState B n)) (ho : adaptiveBoxRun p bs a = some out) :
    AdaptiveResultRefines R out (adaptiveTapeReplay fallback ds y) := by
  induction h generalizing a y with
  | nil =>
    have eq : some a = out := Option.some.inj ho
    subst out
    exact ha
  | @cons b d bs ds hb ht ih =>
    cases hu : adaptiveBoxUpdate p b a with
    | none => simp [adaptiveBoxRun,hu] at ho
    | some v =>
      have hr := adaptive_box_update_sound p R b d fallback hb a y ha v hu
      cases v with
      | none =>
        have eq : none = out := by simpa [adaptiveBoxRun,hu] using ho
        subst out
        exact adaptive_tape_replay_zero fallback ds _ hr
      | some next =>
        exact ih next _ hr (by simpa [adaptiveBoxRun,hu] using ho)

theorem adaptive_box_evidence_sound (R : B → X → Prop) (out : Option (ContinuousBoxState B n))
    (y : ScaledPopulation X n) (h : AdaptiveResultRefines R out y) : Contains (boxEvidence out).real y.1.toReal := by
  cases out with
  | none =>
    change y.1 = 0 at h
    simpa [boxEvidence,h] using rat_point_sound 0
  | some a => exact h.2.1

/-- Retry an entire run with one fixed indexed tape. A certified skip
and certified extinction are successful outcomes; unresolved is not. -/
def adaptivePrecisionRun (bs : List (Nat → AdaptiveBoxStage B n)) (a : Nat → ContinuousBoxState B n)
    (ps : List Nat) : Option (Nat × Option (ContinuousBoxState B n)) :=
  ps.findSome? (fun p => (adaptiveBoxRun p (bs.map (fun b => b p)) (a p)).map (fun v => (p,v)))

theorem adaptive_precision_witness (bs : List (Nat → AdaptiveBoxStage B n)) (a : Nat → ContinuousBoxState B n)
    (ps : List Nat) (p : Nat) (out : Option (ContinuousBoxState B n)) (h : adaptivePrecisionRun bs a ps = some (p,out)) :
    p ∈ ps ∧ adaptiveBoxRun p (bs.map (fun b => b p)) (a p) = some out := by
  induction ps with
  | nil => simp [adaptivePrecisionRun] at h
  | cons k ks ih =>
    cases he : adaptiveBoxRun k (bs.map (fun b => b k)) (a k) with
    | none =>
      obtain ⟨hm,hv⟩ := ih (by simpa [adaptivePrecisionRun,List.findSome?,he] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hv⟩
    | some v =>
      have hh : k = p ∧ v = out := by simpa [adaptivePrecisionRun,List.findSome?,he] using h
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨List.mem_cons_self,he⟩

theorem adaptive_precision_none (bs : List (Nat → AdaptiveBoxStage B n)) (a : Nat → ContinuousBoxState B n)
    (ps : List Nat) : adaptivePrecisionRun bs a ps = none ↔
    ∀ p ∈ ps, adaptiveBoxRun p (bs.map (fun b => b p)) (a p) = none := by
  induction ps with
  | nil => simp [adaptivePrecisionRun]
  | cons k ks ih => cases he : adaptiveBoxRun k (bs.map (fun b => b k)) (a k) <;> simp [adaptivePrecisionRun,List.findSome?,he,ih] at *

theorem adaptive_precision_sound (R : B → X → Prop) (fallback : Fin n)
    (bs : List (Nat → AdaptiveBoxStage B n)) (a : Nat → ContinuousBoxState B n)
    (ds : List (AdaptiveDraw X n)) (y : ScaledPopulation X n) (ps : List Nat) (p : Nat)
    (out : Option (ContinuousBoxState B n))
    (h : ∀ p ∈ ps, List.Forall₂ (AdaptiveBoxRefines R) (bs.map (fun b => b p)) ds ∧ ScaledBoxRefines R (a p) y)
    (ho : adaptivePrecisionRun bs a ps = some (p,out)) :
    AdaptiveResultRefines R out (adaptiveTapeReplay fallback ds y) := by
  obtain ⟨hm,he⟩ := adaptive_precision_witness bs a ps p out ho
  exact adaptive_box_run_sound p R fallback _ ds (h p hm).1 _ y (h p hm).2 out he

end AxiomInfer.SMC

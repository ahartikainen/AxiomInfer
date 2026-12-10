import AxiomInfer.SMC.ContinuousParticle

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics MeasureTheory
open scoped BigOperators

/-- The caller supplies lane-indexed source tapes and state-dependent
potential/mutation enclosures. There is no redraw on numerical failure. -/
structure ContinuousBoxInput (B : Type*) (n : Nat) where
  weights : (Fin n → B) → Fin n → RatInterval
  uniforms : Fin n → RatInterval
  mutate : (Fin n → B) → Fin n → Fin n → Option B

structure ContinuousExactInput (X : Type*) (n : Nat) where
  weights : X → ℝ
  uniforms : Fin n → ℝ
  mutate : (Fin n → X) → Fin n → Fin n → X

variable {B X : Type*} {n : Nat}

def ContinuousInputRefines (R : B → X → Prop) (b : ContinuousBoxInput B n) (r : ContinuousExactInput X n) : Prop :=
  (∀ x, 0 ≤ r.weights x) ∧
  (∀ (a : Fin n → B) (x : Fin n → X), (∀ i, R (a i) (x i)) → ∀ i, Contains (b.weights a i).real (r.weights (x i))) ∧
  (∀ i, Contains (b.uniforms i).real (r.uniforms i)) ∧
  (∀ (a : Fin n → B) (x : Fin n → X), (∀ i, R (a i) (x i)) → ∀ j i out, b.mutate a j i = some out → R out (r.mutate x j i))

abbrev ContinuousBoxState (B : Type*) (n : Nat) := (Fin n → B) × RatInterval
abbrev ContinuousExactState (X : Type*) (n : Nat) := (Fin n → X) × ℝ

def ContinuousStateRefines (R : B → X → Prop) (a : ContinuousBoxState B n) (r : ContinuousExactState X n) : Prop :=
  (∀ i, R (a.1 i) (r.1 i)) ∧ Contains a.2.real r.2

/-- `some none` is genuine extinction, with evidence exactly zero.
Outer `none` is unresolved and must not be used as an estimator value. -/
def continuousBoxUpdate (p : Nat) (b : ContinuousBoxInput B n) (a : ContinuousBoxState B n) : Option (Option (ContinuousBoxState B n)) := do
  match ← continuousStageBox p (b.weights a.1) b.uniforms (b.mutate a.1) with
  | none => some none
  | some (pop,factor) => some (some (pop,a.2.mul factor))

noncomputable def continuousExactUpdate (r : ContinuousExactInput X n) (x : ContinuousExactState X n) : Option (Option (ContinuousExactState X n)) := by
  classical
  exact if (∑ i,r.weights (x.1 i))/(n : ℝ) = 0 then some none else
    (HMC.gatherOptions (fun j => idealFiniteSelect (fun i => r.weights (x.1 i)) (r.uniforms j))).map
      (fun ancestors => some (fun j => r.mutate x.1 j (ancestors j),x.2*((∑ i,r.weights (x.1 i))/(n : ℝ))))

def ContinuousResultRefines (R : B → X → Prop) : Option (ContinuousBoxState B n) → Option (ContinuousExactState X n) → Prop
  | none,none => True
  | some a,some x => ContinuousStateRefines R a x
  | _,_ => False

theorem continuous_box_update_sound (p : Nat) (R : B → X → Prop) (b : ContinuousBoxInput B n)
    (r : ContinuousExactInput X n) (h : ContinuousInputRefines R b r)
    (a : ContinuousBoxState B n) (x : ContinuousExactState X n) (hx : ContinuousStateRefines R a x)
    (out : Option (ContinuousBoxState B n)) (ho : continuousBoxUpdate p b a = some out) :
    ∃ ref, continuousExactUpdate r x = some ref ∧ ContinuousResultRefines R out ref := by
  cases hs : continuousStageBox p (b.weights a.1) b.uniforms (b.mutate a.1) with
  | none => simp [continuousBoxUpdate,hs] at ho
  | some stage =>
    cases stage with
    | none =>
      have he : none = out := by simpa [continuousBoxUpdate,hs] using ho
      subst out
      have hz := continuous_stage_box_extinction p _ _ (fun i => r.weights (x.1 i)) (h.2.1 a.1 x.1 hx.1) (fun i => h.1 _) _ hs
      exact ⟨none,by simp [continuousExactUpdate,hz],trivial⟩
    | some res =>
      have he : some (res.1,a.2.mul res.2) = out := by simpa [continuousBoxUpdate,hs] using ho
      subst out
      obtain ⟨hp,hf,anc,ha⟩ := continuous_stage_box_success p _ _ (fun i => r.weights (x.1 i)) r.uniforms (h.2.1 a.1 x.1 hx.1) (fun i => h.1 _)
        h.2.2.1 _ (r.mutate x.1) R (h.2.2.2 a.1 x.1 hx.1) res hs
      have hg := (HMC.gather_options_some (fun j => idealFiniteSelect (fun i => r.weights (x.1 i)) (r.uniforms j)) anc).mpr (fun j => (ha j).1)
      refine ⟨some (fun j => r.mutate x.1 j (anc j),x.2*((∑ i,r.weights (x.1 i))/(n : ℝ))),?_,?_⟩
      · simp [continuousExactUpdate,ne_of_gt hp,hg]
      · exact ⟨fun j => (ha j).2,rat_mul_sound _ _ _ _ hx.2 hf⟩

def continuousBoxRun (p : Nat) : List (ContinuousBoxInput B n) → ContinuousBoxState B n → Option (Option (ContinuousBoxState B n))
  | [],a => some (some a)
  | b::bs,a => do
    match ← continuousBoxUpdate p b a with
    | none => some none
    | some next => continuousBoxRun p bs next

noncomputable def continuousExactRun : List (ContinuousExactInput X n) → ContinuousExactState X n → Option (Option (ContinuousExactState X n))
  | [],x => some (some x)
  | r::rs,x => do
    match ← continuousExactUpdate r x with
    | none => some none
    | some next => continuousExactRun rs next

/-- Every successful finite numerical run (including certified extinction)
refines the same exact tape execution, stage by stage. -/
theorem continuous_box_run_sound (p : Nat) (R : B → X → Prop) (bs : List (ContinuousBoxInput B n))
    (rs : List (ContinuousExactInput X n)) (h : List.Forall₂ (ContinuousInputRefines R) bs rs)
    (a : ContinuousBoxState B n) (x : ContinuousExactState X n) (hx : ContinuousStateRefines R a x)
    (out : Option (ContinuousBoxState B n)) (ho : continuousBoxRun p bs a = some out) :
    ∃ ref, continuousExactRun rs x = some ref ∧ ContinuousResultRefines R out ref := by
  induction h generalizing a x with
  | nil =>
    have he : some a = out := Option.some.inj ho
    subst out
    exact ⟨some x,rfl,hx⟩
  | @cons b r bs rs hb ht ih =>
    cases hs : continuousBoxUpdate p b a with
    | none => simp [continuousBoxRun,hs] at ho
    | some v =>
      obtain ⟨ref,hr,hrel⟩ := continuous_box_update_sound p R b r hb a x hx v hs
      cases v <;> cases ref <;> simp only [ContinuousResultRefines] at hrel
      · have he : none = out := by simpa [continuousBoxRun,hs] using ho
        subst out
        exact ⟨none,by simp [continuousExactRun,hr],trivial⟩
      · rename_i next nextRef
        obtain ⟨result,hresult,hrel'⟩ := ih next nextRef hrel (by simpa [continuousBoxRun,hs] using ho)
        exact ⟨result,by simpa [continuousExactRun,hr] using hresult,hrel'⟩

end AxiomInfer.SMC

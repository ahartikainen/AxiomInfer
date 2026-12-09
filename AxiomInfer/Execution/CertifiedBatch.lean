import AxiomInfer.Execution.FiniteBatch

set_option autoImplicit false
namespace AxiomInfer.Execution

open AxiomInfer.Numerics

/-- A fallible numerical lane may request refinement. Inactive lanes do
not call the evaluator in this pure reference semantics. -/
def certifiedLane {S R : Type*} {n : Nat} (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (i : Fin n) (s : S) (r : R) : Option S :=
  if active i then step i s r else some s

def certifiedBatch {S R : Type*} {n : Nat} (order : Fin n → Fin n)
    (inverse : Fin n → Fin n) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs : Fin n → S) (random : Fin n → R) :
    Option (Fin n → S) :=
  let slots := fun j => certifiedLane active step (order j) (xs (order j)) (random (order j))
  let gathered := fun i => slots (inverse i)
  if h : ∀ i, (gathered i).isSome then some (fun i => (gathered i).get (h i)) else none

theorem certified_batch_refines {S R : Type*} {n : Nat} (order inverse : Fin n → Fin n)
    (horder : ∀ i, order (inverse i) = i) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs out : Fin n → S) (random : Fin n → R)
    (h : certifiedBatch order inverse active step xs random = some out) (i : Fin n) :
    certifiedLane active step i (xs i) (random i) = some (out i) := by
  unfold certifiedBatch at h
  dsimp only at h
  split at h
  next hs =>
    rw [← Option.some.inj h]
    simpa only [horder] using (Option.some_get (hs i)).symm
  next => contradiction

theorem certified_batch_total {S R : Type*} {n : Nat} (order inverse : Fin n → Fin n)
    (horder : ∀ i, order (inverse i) = i) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs : Fin n → S) (random : Fin n → R)
    (ht : ∀ i, (certifiedLane active step i (xs i) (random i)).isSome) :
    ∃ out, certifiedBatch order inverse active step xs random = some out := by
  unfold certifiedBatch
  dsimp only
  have hs : ∀ i, (certifiedLane active step (order (inverse i)) (xs (order (inverse i))) (random (order (inverse i)))).isSome := by
    simpa only [horder] using ht
  rw [dif_pos hs]
  exact ⟨_,rfl⟩

theorem certified_batch_failure {S R : Type*} {n : Nat} (order inverse : Fin n → Fin n)
    (horder : ∀ i, order (inverse i) = i) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs : Fin n → S) (random : Fin n → R)
    (i : Fin n) (hf : certifiedLane active step i (xs i) (random i) = none) :
    certifiedBatch order inverse active step xs random = none := by
  cases he : certifiedBatch order inverse active step xs random with
  | none => rfl
  | some out =>
    have hh := certified_batch_refines order inverse horder active step xs out random he i
    rw [hf] at hh
    contradiction

/-- A successful batch preserves any lane-wise numerical enclosure
relation, under the corresponding pure single-lane contract. -/
theorem certified_batch_sound {S X R T : Type*} {n : Nat} (order inverse : Fin n → Fin n)
    (horder : ∀ i, order (inverse i) = i) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (ref : Fin n → X → T → X)
    (rel : S → X → Prop) (drawRel : R → T → Prop)
    (xs out : Fin n → S) (ys : Fin n → X) (random : Fin n → R) (ideal : Fin n → T)
    (hx : ∀ i, rel (xs i) (ys i)) (hr : ∀ i, drawRel (random i) (ideal i))
    (hs : ∀ i s x r t o, rel s x → drawRel r t → step i s r = some o → rel o (ref i x t))
    (h : certifiedBatch order inverse active step xs random = some out) (i : Fin n) :
    rel (out i) (if active i then ref i (ys i) (ideal i) else ys i) := by
  have he := certified_batch_refines order inverse horder active step xs out random h i
  cases ha : active i with
  | false =>
    simp [certifiedLane,ha] at he
    rw [← he]
    simpa [ha] using hx i
  | true =>
    simp [certifiedLane,ha] at he
    simpa [ha] using hs i (xs i) (ys i) (random i) (ideal i) (out i) (hx i) (hr i) he

/-- Exact-input and complete-key lookup, with a value-level oracle relation.
Cache correctness still requires model/data identity and a certified
AxiomAD evaluation. No native ownership claim is made. -/
def NumericalTapeSound {T X : Type*} (t : NumericalTape T) (oracle : Array ℚ → X)
    (rel : T → X → Prop) : Prop := rel t.payload (oracle t.input)

theorem numerical_tape_lookup_sound {T X : Type*} (t : NumericalTape T) (key : TapeKey)
    (input : Array ℚ) (out : T) (oracle : Array ℚ → X) (rel : T → X → Prop)
    (hc : NumericalTapeSound t oracle rel) (h : lookupTape t key input = some out) :
    rel out (oracle input) := by
  obtain ⟨_,hi,hv⟩ := lookup_tape_sound t key input out h
  rw [← hv,← hi]
  exact hc

def invalidateTape {T : Type*} (_ : NumericalTape T) : Option (NumericalTape T) := none

def cacheRead {T : Type*} (slot : Option (NumericalTape T)) (key : TapeKey) (input : Array ℚ) : Option T :=
  slot.bind (fun t => lookupTape t key input)

theorem invalidated_tape_no_read {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ) :
    cacheRead (invalidateTape t) key input = none := rfl

theorem cache_read_sound {T X : Type*} (slot : Option (NumericalTape T)) (key : TapeKey)
    (input : Array ℚ) (out : T) (oracle : Array ℚ → X) (rel : T → X → Prop)
    (hc : ∀ t, slot = some t → NumericalTapeSound t oracle rel)
    (h : cacheRead slot key input = some out) : rel out (oracle input) := by
  cases slot with
  | none => simp [cacheRead] at h
  | some t => exact numerical_tape_lookup_sound t key input out oracle rel (hc t rfl) h

/-- Validate the actual finite order and inverse before executing. A
malformed schedule is a failure, even when all lane values coincide. -/
def validatedBatch {S R : Type*} {n : Nat} (order inverse : Fin n -> Fin n)
    (active : Fin n -> Bool) (step : Fin n -> S -> R -> Option S)
    (xs : Fin n -> S) (random : Fin n -> R) : Option (Fin n -> S) :=
  if ∀ i, order (inverse i) = i then certifiedBatch order inverse active step xs random else none

theorem validated_batch_refines {S R : Type*} {n : Nat} (order inverse : Fin n -> Fin n)
    (active : Fin n -> Bool) (step : Fin n -> S -> R -> Option S) (xs out : Fin n -> S)
    (random : Fin n -> R) (h : validatedBatch order inverse active step xs random = some out) :
    (∀ i, order (inverse i) = i) ∧ (∀ i, certifiedLane active step i (xs i) (random i) = some (out i)) := by
  unfold validatedBatch at h
  split at h
  next he => exact ⟨he,certified_batch_refines order inverse he active step xs out random h⟩
  next => contradiction

theorem validated_batch_bad_order {S R : Type*} {n : Nat} (order inverse : Fin n -> Fin n)
    (active : Fin n -> Bool) (step : Fin n -> S -> R -> Option S) (xs : Fin n -> S)
    (random : Fin n -> R) (i : Fin n) (h : order (inverse i) ≠ i) :
    validatedBatch order inverse active step xs random = none := by
  unfold validatedBatch
  split
  next he => exact False.elim (h (he i))
  next => rfl

end AxiomInfer.Execution

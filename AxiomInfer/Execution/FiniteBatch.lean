import AxiomInfer.Execution.Schedule
import AxiomInfer.Execution.Tape
import AxiomInfer.Numerics.VectorInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace AxiomInfer.Execution

open AxiomInfer.Numerics

/-- Actual executable immutable array gather. The finite permutation is
part of the API, not an unchecked list of output IDs. -/
def slotArray {S R : Type*} {n : Nat}
    (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) : Array S :=
  Array.ofFn (evaluateSlot order step xs random)

theorem slot_array_size {S R : Type*} {n : Nat}
    (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) : (slotArray order step xs random).size = n := by
  simp [slotArray]

def gatherArray {S R : Type*} {n : Nat} (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) : Fin n → S := fun i =>
  (slotArray order step xs random)[(order.symm i).val]'(by rw [slot_array_size]; exact (order.symm i).isLt)

theorem gather_array_serial {S R : Type*} {n : Nat} (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) : gatherArray order step xs random = serialRound step xs random := by
  funext i
  simp [gatherArray, slotArray, evaluateSlot, serialRound]

/-- Inactive chains must not advance, even if a backend uses padded lanes.
The model evaluates an immutable round snapshot. -/
def maskedStep {S R : Type*} {n : Nat} (active : Fin n → Bool) (step : Fin n → S → R → S)
    (i : Fin n) (s : S) (r : R) : S := if active i then step i s r else s

theorem masked_array_inactive {S R : Type*} {n : Nat} (order : Fin n ≃ Fin n)
    (active : Fin n → Bool) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) (i : Fin n) (hi : active i = false) :
    gatherArray order (maskedStep active step) xs random i = xs i := by
  rw [gather_array_serial]
  simp [serialRound, maskedStep, hi]

theorem masked_array_active {S R : Type*} {n : Nat} (order : Fin n ≃ Fin n)
    (active : Fin n → Bool) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) (i : Fin n) (hi : active i = true) :
    gatherArray order (maskedStep active step) xs random i = step i (xs i) (random i) := by
  rw [gather_array_serial]
  simp [serialRound, maskedStep, hi]

/-- Different evaluation orders need not return identical rounded
endpoints, but both must enclose the same exact reduction. -/
theorem permuted_sum_sound {n : Nat} (p : Nat) (order : Fin n ≃ Fin n)
    (a : Fin n → RatInterval) (x : Fin n → ℝ)
    (h : ∀ i, Contains (a i).real (x i)) :
    Contains (vectorSum p n (a ∘ order)).real (∑ i, x i) := by
  have hh := vector_sum_sound p n (a ∘ order) (x ∘ order) (fun i => h (order i))
  change Contains (vectorSum p n (a ∘ order)).real (∑ i, x (order i)) at hh
  rw [Equiv.sum_comp order x] at hh
  exact hh

/-- Cache the exact numerical input, not a hash alone. Payload may be
primal/adjoint intervals or another finite numerical representation. -/
structure NumericalTape (T : Type*) where
  key : TapeKey
  input : Array ℚ
  payload : T

def lookupTape {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ) : Option T :=
  if t.key = key ∧ t.input = input then some t.payload else none

theorem lookup_tape_sound {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ) (v : T)
    (h : lookupTape t key input = some v) : t.key = key ∧ t.input = input ∧ t.payload = v := by
  unfold lookupTape at h
  split at h
  next he => exact ⟨he.1,he.2,Option.some.inj h⟩
  next => contradiction

theorem lookup_tape_stale {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ)
    (h : t.key.generation ≠ key.generation) : lookupTape t key input = none := by
  unfold lookupTape
  split
  next he => exact False.elim (h (congrArg TapeKey.generation he.1))
  next => rfl

theorem lookup_tape_wrong_input {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ)
    (h : t.input ≠ input) : lookupTape t key input = none := by
  simp [lookupTape,h]

theorem lookup_tape_wrong_backend {T : Type*} (t : NumericalTape T) (key : TapeKey) (input : Array ℚ)
    (h : t.key.backend ≠ key.backend) : lookupTape t key input = none := by
  unfold lookupTape
  split
  next he => exact False.elim (h (congrArg TapeKey.backend he.1))
  next => rfl

end AxiomInfer.Execution

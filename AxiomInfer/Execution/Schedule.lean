import AxiomInfer.Probability.FiniteKernel
import AxiomInfer.Execution.Random

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Execution

/-- Each chain consumes its own logical random stream, and all reads are
from an immutable snapshot. The deterministic evaluator is pure. -/
def serialRound {S R : Type*} {n : Nat}
    (step : Fin n → S → R → S) (xs : Fin n → S) (random : Fin n → R) : Fin n → S :=
  fun i => step i (xs i) (random i)

/-- Evaluate arbitrary work-slot ordering, writing results back to chain IDs.
This is the denotation of a legal CPU/GPU/hybrid independent-chain round,
not a claim that a native concurrent program implements it. -/
def evaluateSlot {S R : Type*} {n : Nat}
    (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) (slot : Fin n) : S :=
  step (order slot) (xs (order slot)) (random (order slot))

def scheduledRound {S R : Type*} {n : Nat}
    (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) : Fin n → S :=
  fun i => evaluateSlot order step xs random (order.symm i)

theorem scheduled_round_eq_serial {S R : Type*} {n : Nat}
    (order : Fin n ≃ Fin n) (step : Fin n → S → R → S)
    (xs : Fin n → S) (random : Fin n → R) :
    scheduledRound order step xs random = serialRound step xs random := by
  funext i
  simp [scheduledRound, evaluateSlot, serialRound]

def serialRounds {S R : Type*} {n : Nat} (step : Fin n → S → R → S)
    (random : Nat → Fin n → R) : Nat → (Fin n → S) → (Fin n → S)
  | 0, xs => xs
  | t+1, xs => serialRound step (serialRounds step random t xs) (random t)

def scheduledRounds {S R : Type*} {n : Nat} (order : Nat → (Fin n ≃ Fin n))
    (step : Fin n → S → R → S) (random : Nat → Fin n → R) :
    Nat → (Fin n → S) → (Fin n → S)
  | 0, xs => xs
  | t+1, xs => scheduledRound (order t) step (scheduledRounds order step random t xs) (random t)

theorem scheduled_rounds_eq_serial {S R : Type*} {n : Nat}
    (order : Nat → (Fin n ≃ Fin n)) (step : Fin n → S → R → S)
    (random : Nat → Fin n → R) (t : Nat) (xs : Fin n → S) :
    scheduledRounds order step random t xs = serialRounds step random t xs := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [scheduledRounds, serialRounds, scheduled_round_eq_serial, ih]

/-- Two independent finite kernels preserve the product of their invariant
weights. Nested sums are the explicit product-measure semantics. -/
theorem independent_product_invariant {S T : Type*} [Fintype S] [Fintype T]
    (w : S → ℝ) (u : T → ℝ) (K : Finite.Kernel S) (L : Finite.Kernel T)
    (hK : Finite.Invariant w K) (hL : Finite.Invariant u L) (x : S) (y : T) :
    (∑ a, ∑ b, (w a * u b) * (K.mass a x * L.mass b y)) = w x * u y := by
  calc
    (∑ a, ∑ b, (w a * u b) * (K.mass a x * L.mass b y)) =
        ∑ a, (w a * K.mass a x) * (∑ b, u b * L.mass b y) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = w x * u y := by rw [hL y, ← Finset.sum_mul, hK x]

end AxiomInfer.Execution

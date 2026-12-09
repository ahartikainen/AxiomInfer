import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Finite

/-- Finite-state reference kernel over exact reals. This is not yet a
continuous-state Markov kernel. -/
structure Kernel (S : Type*) [Fintype S] where
  mass : S → S → ℝ
  nonneg : ∀ x y, 0 ≤ mass x y
  row_sum : ∀ x, (∑ y, mass x y) = 1

/-- Balance is meaningful even for unnormalized weights. -/
def DetailedBalance {S : Type*} [Fintype S]
    (w : S → ℝ) (K : Kernel S) : Prop :=
  ∀ x y, w x * K.mass x y = w y * K.mass y x

def Invariant {S : Type*} [Fintype S]
    (w : S → ℝ) (K : Kernel S) : Prop :=
  ∀ y, (∑ x, w x * K.mass x y) = w y

theorem balance_implies_invariant {S : Type*} [Fintype S]
    (w : S → ℝ) (K : Kernel S) (h : DetailedBalance w K) : Invariant w K := by
  intro y
  calc
    (∑ x, w x * K.mass x y) = ∑ x, w y * K.mass y x := by
      apply Finset.sum_congr rfl
      intro x _
      exact h x y
    _ = w y * (∑ x, K.mass y x) := by rw [Finset.mul_sum]
    _ = w y := by rw [K.row_sum, mul_one]

/-- Sequential composition. Reversibility need not survive composition. -/
noncomputable def compose {S : Type*} [Fintype S] (K L : Kernel S) : Kernel S where
  mass x y := ∑ z, K.mass x z * L.mass z y
  nonneg x y := Finset.sum_nonneg (fun z _ => mul_nonneg (K.nonneg x z) (L.nonneg z y))
  row_sum x := by
    calc
      (∑ y, ∑ z, K.mass x z * L.mass z y) =
          ∑ z, ∑ y, K.mass x z * L.mass z y := by rw [Finset.sum_comm]
      _ = ∑ z, K.mass x z * (∑ y, L.mass z y) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
      _ = 1 := by simp only [L.row_sum, mul_one, K.row_sum]

theorem compose_invariant {S : Type*} [Fintype S] (w : S → ℝ)
    (K L : Kernel S) (hK : Invariant w K) (hL : Invariant w L) :
    Invariant w (compose K L) := by
  intro y
  change (∑ x, w x * (∑ z, K.mass x z * L.mass z y)) = w y
  calc
    (∑ x, w x * (∑ z, K.mass x z * L.mass z y)) =
        ∑ x, ∑ z, (w x * K.mass x z) * L.mass z y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = ∑ z, ∑ x, (w x * K.mass x z) * L.mass z y := by rw [Finset.sum_comm]
    _ = ∑ z, (∑ x, w x * K.mass x z) * L.mass z y := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
    _ = ∑ z, w z * L.mass z y := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hK z]
    _ = w y := hL y

/-- State-independent convex mixture. A state-dependent selector needs a
separate invariance argument. -/
noncomputable def mixture {S : Type*} [Fintype S] (K L : Kernel S)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : Kernel S where
  mass x y := a * K.mass x y + (1-a) * L.mass x y
  nonneg x y := add_nonneg (mul_nonneg ha (K.nonneg x y))
    (mul_nonneg (sub_nonneg.mpr ha1) (L.nonneg x y))
  row_sum x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, K.row_sum, L.row_sum]
    ring

theorem mixture_invariant {S : Type*} [Fintype S] (w : S → ℝ)
    (K L : Kernel S) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hK : Invariant w K) (hL : Invariant w L) : Invariant w (mixture K L a ha ha1) := by
  intro y
  change (∑ x, w x * (a * K.mass x y + (1-a) * L.mass x y)) = w y
  calc
    (∑ x, w x * (a * K.mass x y + (1-a) * L.mass x y)) =
      ∑ x, (a * (w x * K.mass x y) + (1-a) * (w x * L.mass x y)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = w y := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK y, hL y]
      ring

end AxiomInfer.Finite

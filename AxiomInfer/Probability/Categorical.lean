import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace AxiomInfer.Probability

/-- Exact integer-weight categorical selection by a zero-based uniform rank.
This is the executable linear scan used as a reference for SMC resampling
and discrete multinomial tree choices. A zero weight occupies no ranks. -/
def selectRank : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: ws, r => if r < w then some 0 else (selectRank ws (r-w)).map Nat.succ

def prefixWeight (ws : List Nat) (i : Nat) : Nat := (ws.take i).sum

def weightAt (ws : List Nat) (i : Nat) : Nat := (ws[i]?).getD 0

theorem select_rank_none (ws : List Nat) (r : Nat) :
    selectRank ws r = none ↔ ws.sum ≤ r := by
  induction ws generalizing r with
  | nil => simp [selectRank]
  | cons w ws ih =>
    by_cases h : r < w
    · simp [selectRank, h]
      omega
    · simp [selectRank, h, ih]
      omega

theorem select_rank_interval (ws : List Nat) (r i : Nat) :
    selectRank ws r = some i ↔ i < ws.length ∧
      prefixWeight ws i ≤ r ∧ r < prefixWeight ws i + weightAt ws i := by
  induction ws generalizing r i with
  | nil => simp [selectRank, prefixWeight, weightAt]
  | cons w ws ih =>
    cases i with
    | zero =>
      by_cases h : r < w
      · simp [selectRank, h, prefixWeight, weightAt]
      · cases he : selectRank ws (r-w) <;> simp [selectRank, h, he, prefixWeight, weightAt]
    | succ i =>
      by_cases h : r < w
      · simp [selectRank, h, prefixWeight, weightAt, List.take_succ_cons]
        omega
      · have he : (selectRank ws (r-w)).map Nat.succ = some (i+1) ↔
            selectRank ws (r-w) = some i := by
          cases hh : selectRank ws (r-w) <;> simp [hh]
        rw [selectRank, if_neg h, he, ih]
        simp only [prefixWeight, weightAt, List.take_succ_cons, List.sum_cons,
          List.getElem?_cons_succ, List.length_cons]
        omega

theorem prefix_weight_bound (ws : List Nat) (i : Nat) :
    prefixWeight ws i + weightAt ws i ≤ ws.sum := by
  induction ws generalizing i with
  | nil => simp [prefixWeight, weightAt]
  | cons w ws ih =>
    cases i with
    | zero => simp [prefixWeight, weightAt]
    | succ i =>
      have hh := ih i
      simp only [prefixWeight, weightAt, List.take_succ_cons, List.sum_cons,
        List.getElem?_cons_succ] at hh ⊢
      omega

theorem select_rank_zero_impossible (ws : List Nat) (r i : Nat)
    (h : weightAt ws i = 0) : selectRank ws r ≠ some i := by
  intro he
  have hh := (select_rank_interval ws r i).mp he
  omega

/-- Rank preimage is an exact interval, so there is no rounding in the
categorical decision for integer weights. -/
theorem select_rank_preimage (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    (Finset.range ws.sum).filter (fun r => selectRank ws r = some i) =
      Finset.Ico (prefixWeight ws i) (prefixWeight ws i + weightAt ws i) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, select_rank_interval, hi, true_and,
    Finset.mem_Ico]
  have hb := prefix_weight_bound ws i
  omega

theorem select_rank_count (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    ((Finset.range ws.sum).filter (fun r => selectRank ws r = some i)).card = weightAt ws i := by
  rw [select_rank_preimage ws i hi, Nat.card_Ico]
  omega

/-- Every rank below positive total weight selects a valid entry. -/
theorem select_rank_total (ws : List Nat) (r : Nat) (hr : r < ws.sum) :
    ∃ i, selectRank ws r = some i ∧ i < ws.length ∧ 0 < weightAt ws i := by
  cases h : selectRank ws r with
  | none => have hh := (select_rank_none ws r).mp h; omega
  | some i =>
    have hh := (select_rank_interval ws r i).mp h
    exact ⟨i, rfl, hh.1, by omega⟩

end AxiomInfer.Probability

import AxiomInfer.MCMC.NUTS.TreeBuilder
import AxiomInfer.MCMC.NUTS.Reroot
import AxiomInfer.Probability.Categorical
import Mathlib.Data.List.OfFn

set_option autoImplicit false
namespace AxiomInfer.NUTS

/-- Root-independent node tests on a fixed, temporally ordered dyadic window.
A leaf is always admissible (so the chain can hold); a larger block is
admissible only if its own test AND both children pass. -/
def admissible (test : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | d+1, k => test (d+1) k && admissible test d (2*k) && admissible test d (2*k+1)

def ancestor (d i : Nat) : Nat := i / 2^d

theorem ancestor_parent (d i : Nat) : ancestor (d+1) i = ancestor d i / 2 := by
  simp [ancestor, pow_succ, Nat.div_div_eq_div_mul]

theorem same_ancestor_up (d e i j : Nat) (hde : d ≤ e)
    (h : ancestor d i = ancestor d j) : ancestor e i = ancestor e j := by
  induction e with
  | zero =>
    have hd : d = 0 := by omega
    simpa [hd] using h
  | succ e ih =>
    by_cases hd : d = e+1
    · simpa [hd] using h
    · rw [ancestor_parent, ancestor_parent, ih (by omega)]

theorem admissible_child (test : Nat → Nat → Bool) (d k : Nat)
    (h : admissible test (d+1) k = true) :
    admissible test d (2*k) = true ∧ admissible test d (2*k+1) = true := by
  simp only [admissible, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem admissible_ancestor_child (test : Nat → Nat → Bool) (d i : Nat)
    (h : admissible test (d+1) (ancestor (d+1) i) = true) :
    admissible test d (ancestor d i) = true := by
  rw [ancestor_parent] at h
  have hc := admissible_child test d (ancestor d i / 2) h
  have hm := Nat.mod_add_div (ancestor d i) 2
  have hr := Nat.mod_lt (ancestor d i) (by decide : 0 < 2)
  rcases (show ancestor d i = 2*(ancestor d i/2) ∨ ancestor d i = 2*(ancestor d i/2)+1 by omega) with he|he
  · convert hc.1 using 1
    exact congrArg (admissible test d) he
  · convert hc.2 using 1
    exact congrArg (admissible test d) he

/-- Largest admissible ancestor; a failed proposed doubling is discarded
in its entirety. This is a conservative NUTS-style trajectory rule. -/
def stopDepth (test : Nat → Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if admissible test (d+1) (ancestor (d+1) i) then d+1 else stopDepth test i d

theorem stop_depth_le (test : Nat → Nat → Bool) (i D : Nat) : stopDepth test i D ≤ D := by
  induction D with
  | zero => rfl
  | succ d ih => simp only [stopDepth]; split <;> omega

theorem stop_depth_valid (test : Nat → Nat → Bool) (i D : Nat) :
    admissible test (stopDepth test i D) (ancestor (stopDepth test i D) i) = true := by
  induction D with
  | zero => rfl
  | succ d ih =>
    simp only [stopDepth]
    split
    · assumption
    · exact ih

theorem stop_depth_maximal (test : Nat → Nat → Bool) (i D d : Nat) (hd : d ≤ D)
    (hv : admissible test d (ancestor d i) = true) : d ≤ stopDepth test i D := by
  induction D with
  | zero => simp [stopDepth] at *; omega
  | succ D ih =>
    simp only [stopDepth]
    split
    · exact hd
    · have hlt : d ≤ D := by
        by_contra hn
        have he : d = D+1 := by omega
        subst d
        contradiction
      exact ih hlt

/-- Bottom-up stopped search. Failed children force all larger ancestors
 to fail; no later successful endpoint test can revive a failed block. -/
def growDepth (test : Nat → Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    let prev := growDepth test i d
    if prev = d && admissible test (d+1) (ancestor (d+1) i) then d+1 else prev

theorem grow_depth_eq_stop (test : Nat → Nat → Bool) (i D : Nat) :
    growDepth test i D = stopDepth test i D := by
  induction D with
  | zero => rfl
  | succ d ih =>
    simp only [growDepth, ih, stopDepth]
    by_cases h : admissible test (d+1) (ancestor (d+1) i) = true
    · have hc := admissible_ancestor_child test d i h
      have he : stopDepth test i d = d := Nat.le_antisymm (stop_depth_le test i d)
        (stop_depth_maximal test i d d (Nat.le_refl _) hc)
      simp [h, he]
    · simp [h]

/-- All roots inside the selected block choose the same block. No assumed
reroot law or exhaustive table validation is needed. -/
theorem stop_depth_reroot (test : Nat → Nat → Bool) (D i j : Nat)
    (h : ancestor (stopDepth test i D) i = ancestor (stopDepth test i D) j) :
    stopDepth test j D = stopDepth test i D := by
  induction D with
  | zero => rfl
  | succ d ih =>
    have hp := same_ancestor_up _ _ _ _ (stop_depth_le test i (d+1)) h
    simp only [stopDepth]
    rw [← hp]
    by_cases hv : admissible test (d+1) (ancestor (d+1) i) = true
    · simp [hv]
    · simp [hv]
      apply ih
      simpa [stopDepth, hv] using h

def sameStopped (test : Nat → Nat → Bool) (D i j : Nat) : Bool :=
  decide (ancestor (growDepth test i D) i = ancestor (growDepth test i D) j)

theorem same_stopped_refl (test : Nat → Nat → Bool) (D i : Nat) : sameStopped test D i i = true := by
  simp [sameStopped]

theorem same_stopped_row (test : Nat → Nat → Bool) (D i j : Nat)
    (h : sameStopped test D i j = true) (k : Nat) :
    sameStopped test D i k = sameStopped test D j k := by
  unfold sameStopped at *
  simp only [decide_eq_true_eq, grow_depth_eq_stop] at h
  simp only [grow_depth_eq_stop]
  rw [stop_depth_reroot test D i j h, h]

theorem same_stopped_symm (test : Nat → Nat → Bool) (D i j : Nat)
    (h : sameStopped test D i j = true) : sameStopped test D j i = true := by
  rw [← same_stopped_row test D i j h i, same_stopped_refl]

/-- Actual integer-rank selection on the stopped block; leaves outside the
block have weight zero. No floating conversion is performed. -/
def stoppedWeights {D : Nat} (test : Nat → Nat → Bool) (w : Fin (2^D) → Nat) (i : Fin (2^D)) : List Nat :=
  List.ofFn (fun j => if sameStopped test D i.val j.val then w j else 0)

def stoppedSelect {D : Nat} (test : Nat → Nat → Bool) (w : Fin (2^D) → Nat) (i : Fin (2^D)) (r : Nat) : Option Nat :=
  Probability.selectRank (stoppedWeights test w i) r

theorem stopped_weights_reroot {D : Nat} (test : Nat → Nat → Bool) (w : Fin (2^D) → Nat)
    (i j : Fin (2^D)) (h : sameStopped test D i.val j.val = true) :
    stoppedWeights test w i = stoppedWeights test w j := by
  unfold stoppedWeights
  congr 1
  funext k
  rw [same_stopped_row test D i.val j.val h k.val]

theorem stopped_select_reroot {D : Nat} (test : Nat → Nat → Bool) (w : Fin (2^D) → Nat)
    (i j : Fin (2^D)) (h : sameStopped test D i.val j.val = true) (r : Nat) :
    stoppedSelect test w i r = stoppedSelect test w j r := by
  simp only [stoppedSelect, stopped_weights_reroot test w i j h]

theorem stopped_select_count {D : Nat} (test : Nat → Nat → Bool) (w : Fin (2^D) → Nat)
    (i j : Fin (2^D)) :
    ((Finset.range (stoppedWeights test w i).sum).filter (fun r => stoppedSelect test w i r = some j.val)).card =
      if sameStopped test D i.val j.val then w j else 0 := by
  unfold stoppedSelect
  rw [Probability.select_rank_count]
  · simp [Probability.weightAt, stoppedWeights, List.getElem?_ofFn, j.isLt]
  · simpa [stoppedWeights] using j.isLt

end AxiomInfer.NUTS

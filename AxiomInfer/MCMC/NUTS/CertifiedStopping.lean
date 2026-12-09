import AxiomInfer.MCMC.NUTS.DyadicStopping
import AxiomInfer.MCMC.NUTS.NumericalTree

set_option autoImplicit false
namespace AxiomInfer.NUTS

open AxiomInfer.Numerics

/-- A numerical node evaluator either certifies a Boolean answer or
 requests refinement. Failure is distinct from a certified U-turn. -/
def checkedNode (a b : RatInterval) : Option Bool :=
  match stopDecision a b with
  | .stop => some false
  | .continue => some true
  | .refine => none

theorem checked_node_sound (a b : RatInterval) (x y : ℝ) (ha : Contains a.real x) (hb : Contains b.real y)
    (c : Bool) (hc : checkedNode a b = some c) : c = decide (0 ≤ x ∧ 0 ≤ y) := by
  cases h : stopDecision a b with
  | stop =>
    have hp := stop_decision_sound a b x y ha hb h
    have hn : ¬ (0 ≤ x ∧ 0 ≤ y) := by
      intro hq
      rcases hp with hp|hp
      · exact (not_lt_of_ge hq.1 hp)
      · exact (not_lt_of_ge hq.2 hp)
    simp [checkedNode,h] at hc
    simp [← hc,hn]
  | «continue» =>
    have hp := continue_decision_sound a b x y ha hb h
    simp [checkedNode,h] at hc
    simp [← hc,hp]
  | «refine» => simp [checkedNode,h] at hc

/-- Reference checked recursive node validity. Stop early at any certified
 failure. An ambiguous test propagates rather than becoming a false test. -/
def checkedAdmissible (test : Nat → Nat → Option Bool) : Nat → Nat → Option Bool
  | 0, _ => some true
  | d+1, k => do
    let b ← test (d+1) k
    if !b then return false
    let l ← checkedAdmissible test d (2*k)
    if !l then return false
    checkedAdmissible test d (2*k+1)

def TestRefines (check : Nat → Nat → Option Bool) (test : Nat → Nat → Bool) : Prop :=
  ∀ d k b, check d k = some b → test d k = b

theorem checked_admissible_sound (check : Nat → Nat → Option Bool) (test : Nat → Nat → Bool)
    (h : TestRefines check test) (d k : Nat) (b : Bool) (hb : checkedAdmissible check d k = some b) :
    admissible test d k = b := by
  induction d generalizing k b with
  | zero => simpa [checkedAdmissible,admissible] using hb
  | succ d ih =>
    cases hc : check (d+1) k with
    | none => simp [checkedAdmissible,hc] at hb
    | some c =>
      have ht := h _ _ _ hc
      cases c with
      | false => simpa [checkedAdmissible,admissible,hc,ht] using hb
      | true =>
        cases hl : checkedAdmissible check d (2*k) with
        | none => simp [checkedAdmissible,hc,hl] at hb
        | some l =>
          have hl' := ih _ _ hl
          cases l with
          | false => simpa [checkedAdmissible,admissible,hc,ht,hl,hl'] using hb
          | true =>
            have hr : checkedAdmissible check d (2*k+1) = some b := by simpa [checkedAdmissible,hc,hl] using hb
            simp [admissible,ht,hl',ih _ _ hr]

def checkedGrow (check : Nat → Nat → Option Bool) (i : Nat) : Nat → Option Nat
  | 0 => some 0
  | d+1 => do
    let prev ← checkedGrow check i d
    if prev ≠ d then return prev
    let valid ← checkedAdmissible check (d+1) (ancestor (d+1) i)
    return if valid then d+1 else prev

theorem checked_grow_sound (check : Nat → Nat → Option Bool) (test : Nat → Nat → Bool)
    (h : TestRefines check test) (i D d : Nat) (hd : checkedGrow check i D = some d) :
    growDepth test i D = d := by
  induction D generalizing d with
  | zero => simpa [checkedGrow,growDepth] using hd
  | succ D ih =>
    cases hp : checkedGrow check i D with
    | none => simp [checkedGrow,hp] at hd
    | some prev =>
      have he := ih _ hp
      by_cases hh : prev = D
      · cases hb : checkedAdmissible check (D+1) (ancestor (D+1) i) with
        | none => simp [checkedGrow,hp,hh,hb] at hd
        | some b =>
          have hb' := checked_admissible_sound check test h _ _ _ hb
          simpa [checkedGrow,hp,hh,hb,growDepth,he,hb'] using hd
      · simpa [checkedGrow,hp,hh,growDepth,he] using hd

/-- Combine certified stopping with exact rank selection. The rank must
 be supplied for the final masked mass, and numerical failures remain
 distinguishable from a successful return of the root. -/
def checkedStoppedSelect {D : Nat} (check : Nat → Nat → Option Bool) (w : Fin (2^D) → Nat)
    (i : Fin (2^D)) (r : Nat) : Option Nat := do
  let d ← checkedGrow check i.val D
  Probability.selectRank (List.ofFn (fun j : Fin (2^D) => if ancestor d i.val = ancestor d j.val then w j else 0)) r

theorem checked_stopped_select_sound {D : Nat} (check : Nat → Nat → Option Bool) (test : Nat → Nat → Bool)
    (h : TestRefines check test) (w : Fin (2^D) → Nat) (i : Fin (2^D)) (r j : Nat)
    (hj : checkedStoppedSelect check w i r = some j) : stoppedSelect test w i r = some j := by
  cases hg : checkedGrow check i.val D with
  | none => simp [checkedStoppedSelect,hg] at hj
  | some d =>
    have hd := checked_grow_sound check test h _ _ _ hg
    simpa [checkedStoppedSelect,hg,stoppedSelect,stoppedWeights,sameStopped,hd] using hj

end AxiomInfer.NUTS

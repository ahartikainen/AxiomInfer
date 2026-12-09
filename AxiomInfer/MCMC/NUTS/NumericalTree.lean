import AxiomInfer.Numerics.VectorInterval
import AxiomInfer.MCMC.NUTS.Specification
import AxiomInfer.Probability.Categorical

set_option autoImplicit false

namespace AxiomInfer.NUTS

open AxiomInfer.Numerics

inductive StopDecision where
  | stop | continue | refine
  deriving DecidableEq, Repr

/-- Two boundary tests of the generalized U-turn criterion. An uncertain
sign is not silently assigned a truth value. This does not by itself
verify the full recursive NUTS stopping rule. -/
def stopDecision (left right : RatInterval) : StopDecision :=
  if left.hi < 0 ∨ right.hi < 0 then .stop
  else if 0 ≤ left.lo ∧ 0 ≤ right.lo then .continue
  else .refine

theorem stop_decision_sound (a b : RatInterval) (x y : ℝ)
    (ha : Contains a.real x) (hb : Contains b.real y) (h : stopDecision a b = .stop) : x < 0 ∨ y < 0 := by
  unfold stopDecision at h
  split at h
  next hs =>
    rcases hs with hl | hr
    · left
      have hh : (a.hi : ℝ) < 0 := by exact_mod_cast hl
      exact lt_of_le_of_lt ha.2 hh
    · right
      have hh : (b.hi : ℝ) < 0 := by exact_mod_cast hr
      exact lt_of_le_of_lt hb.2 hh
  next => split at h <;> contradiction

theorem continue_decision_sound (a b : RatInterval) (x y : ℝ)
    (ha : Contains a.real x) (hb : Contains b.real y) (h : stopDecision a b = .continue) : 0 ≤ x ∧ 0 ≤ y := by
  unfold stopDecision at h
  split at h
  next => contradiction
  next =>
    split at h
    next hs =>
      have hla : 0 ≤ (a.lo : ℝ) := by exact_mod_cast hs.1
      have hlb : 0 ≤ (b.lo : ℝ) := by exact_mod_cast hs.2
      exact ⟨le_trans hla ha.1, le_trans hlb hb.1⟩
    next => contradiction

def boxUTurn {d : Nat} (p : Nat) (left right rho : Fin d → RatInterval) : StopDecision :=
  stopDecision (vectorDot p left rho) (vectorDot p right rho)

theorem box_uturn_stop_sound {d : Nat} (p : Nat) (left right rho : Fin d → RatInterval)
    (velocity : Vec d → Vec d) (tree : TreeSummary d)
    (hl : ∀ i, Contains (left i).real (velocity tree.left.2 i))
    (hr : ∀ i, Contains (right i).real (velocity tree.right.2 i))
    (hm : ∀ i, Contains (rho i).real (tree.rho i)) (h : boxUTurn p left right rho = .stop) :
    UTurn velocity tree := by
  exact stop_decision_sound _ _ _ _ (vector_dot_sound p _ _ _ _ hl hm) (vector_dot_sound p _ _ _ _ hr hm) h

theorem box_uturn_continue_sound {d : Nat} (p : Nat) (left right rho : Fin d → RatInterval)
    (velocity : Vec d → Vec d) (tree : TreeSummary d)
    (hl : ∀ i, Contains (left i).real (velocity tree.left.2 i))
    (hr : ∀ i, Contains (right i).real (velocity tree.right.2 i))
    (hm : ∀ i, Contains (rho i).real (tree.rho i)) (h : boxUTurn p left right rho = .continue) :
    ¬ UTurn velocity tree := by
  have hn := continue_decision_sound _ _ _ _ (vector_dot_sound p _ _ _ _ hl hm) (vector_dot_sound p _ _ _ _ hr hm) h
  intro hu
  rcases hu with hu | hu
  · exact (not_lt_of_ge hn.1) hu
  · exact (not_lt_of_ge hn.2) hu

/-- Rank-based tree selection. Left/right subtrees keep their local index;
only integer masses and the same logical rank are needed for merging. -/
def mergeRank (left right : List Nat) (r : Nat) : Option Nat :=
  if r < left.sum then Probability.selectRank left r
  else (Probability.selectRank right (r-left.sum)).map (fun i => left.length+i)

theorem merge_rank_eq_flat (left right : List Nat) (r : Nat) :
    mergeRank left right r = Probability.selectRank (left++right) r := by
  induction left generalizing r with
  | nil => simp [mergeRank]
  | cons w ws ih =>
    rw [mergeRank, List.sum_cons, List.length_cons, List.cons_append, Probability.selectRank]
    by_cases hw : r < w
    · have ht : r < w+ws.sum := by omega
      simp [ht, hw, Probability.selectRank]
    · simp only [Probability.selectRank, hw, ite_false]
      rw [← ih]
      by_cases hs : r-w < ws.sum
      · have ht : r < w+ws.sum := by omega
        simp [ht, mergeRank, Probability.selectRank, hw, hs]
      · have ht : ¬ r < w+ws.sum := by omega
        rw [if_neg ht, mergeRank, if_neg hs]
        have he : r-(w+ws.sum) = r-w-ws.sum := by omega
        rw [he, Option.map_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end AxiomInfer.NUTS

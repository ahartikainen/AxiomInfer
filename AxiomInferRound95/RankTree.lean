import AxiomInfer.MCMC.NUTS.NumericalTree
import AxiomInferRound95.WordLoops

set_option autoImplicit false
namespace AxiomInfer.L4Campaign.Round95
open AxiomInfer.Probability AxiomInfer.Execution AxiomInfer.NativeReference

/-- Cached weighted binary tree. Every node carries the two summaries a
native NUTS tree merge needs. This reference verifies rank selection for
an already admitted tree, not the dynamic stopping/rerooting law. -/
inductive RankTree where
  | leaf (w : Nat)
  | node (left right : RankTree) (mass count : Nat)
  deriving Repr, DecidableEq

def RankTree.mass : RankTree → Nat
  | .leaf w => w
  | .node _ _ m _ => m

def RankTree.count : RankTree → Nat
  | .leaf _ => 1
  | .node _ _ _ n => n

def RankTree.weights : RankTree → List Nat
  | .leaf w => [w]
  | .node l r _ _ => l.weights++r.weights

def RankTree.valid : RankTree → Bool
  | .leaf _ => true
  | .node l r m n => l.valid && r.valid && (m == l.mass+r.mass) && (n == l.count+r.count)

def RankTree.join (l r : RankTree) : RankTree := .node l r (l.mass+r.mass) (l.count+r.count)

theorem rank_tree_join_valid (l r : RankTree) (hl : l.valid = true) (hr : r.valid = true) :
    (l.join r).valid = true := by simp [RankTree.join,RankTree.valid,hl,hr]

theorem rank_tree_valid_summary (t : RankTree) (h : t.valid = true) :
    t.mass = t.weights.sum ∧ t.count = t.weights.length := by
  induction t with
  | leaf w => simp [RankTree.mass,RankTree.count,RankTree.weights]
  | node l r m n ihl ihr =>
    simp only [RankTree.valid,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hl,hr⟩,hm⟩,hn⟩ := h
    obtain ⟨hlm,hln⟩ := ihl hl
    obtain ⟨hrm,hrn⟩ := ihr hr
    change m = (l.weights ++ r.weights).sum ∧ n = (l.weights ++ r.weights).length
    simp only [List.sum_append,List.length_append,hm,hn,hlm,hln,hrm,hrn,and_self]

/-- O(depth) lookup after validation; no flattened list is evaluated by
this executable selector. -/
def RankTree.select : RankTree → Nat → Option Nat
  | .leaf w,r => if r < w then some 0 else none
  | .node l r _ _,k => if k < l.mass then l.select k else (r.select (k-l.mass)).map (fun i => l.count+i)

theorem rank_tree_select_refines (t : RankTree) (h : t.valid = true) (r : Nat) :
    t.select r = selectRank t.weights r := by
  induction t generalizing r with
  | leaf w =>
    by_cases hr : r < w <;> simp [RankTree.select,RankTree.weights,selectRank,hr]
  | node l r m n ihl ihr =>
    simp only [RankTree.valid,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hl,hr⟩,_⟩,_⟩ := h
    obtain ⟨hlm,hln⟩ := rank_tree_valid_summary l hl
    simp only [RankTree.select,RankTree.weights,hlm,hln,ihl hl,ihr hr]
    exact AxiomInfer.NUTS.merge_rank_eq_flat _ _ _

theorem rank_tree_select_none (t : RankTree) (h : t.valid = true) (r : Nat) :
    t.select r = none ↔ t.mass ≤ r := by
  rw [rank_tree_select_refines t h,select_rank_none,(rank_tree_valid_summary t h).1]

theorem rank_tree_select_count (t : RankTree) (h : t.valid = true) (i : Nat) (hi : i < t.count) :
    ((Finset.range t.mass).filter (fun r => t.select r = some i)).card = weightAt t.weights i := by
  simp only [rank_tree_select_refines t h,(rank_tree_valid_summary t h).1]
  exact select_rank_count _ _ (by rwa [← (rank_tree_valid_summary t h).2])

theorem rank_tree_select_nonzero (t : RankTree) (h : t.valid = true) (r i : Nat)
    (hs : t.select r = some i) : i < t.count ∧ 0 < weightAt t.weights i := by
  rw [rank_tree_select_refines t h] at hs
  have he := (select_rank_interval _ _ _).mp hs
  rw [(rank_tree_valid_summary t h).2]
  omega

/-- Outer `none` is malformed metadata; `some none` is a valid tree with
no admitted rank. These outcomes must not be conflated. -/
def RankTree.checked (t : RankTree) (r : Nat) : Option (Option Nat) :=
  if t.valid then some (t.select r) else none

theorem rank_tree_checked_invalid (t : RankTree) (r : Nat) :
    t.checked r = none ↔ t.valid = false := by
  cases h : t.valid <;> simp [RankTree.checked,h]

theorem rank_tree_checked_refines (t : RankTree) (r : Nat) (out : Option Nat)
    (h : t.checked r = some out) : t.valid = true ∧ out = selectRank t.weights r := by
  unfold RankTree.checked at h
  split at h
  next hv =>
    rw [← Option.some.inj h]
    exact ⟨hv,rank_tree_select_refines t hv r⟩
  next => contradiction

/-- All rejected words are exactly the incomplete residue block. -/
theorem bounded_rank_retry_count (capacity b : Nat) (hb : 0 < b) :
    ((Finset.range capacity).filter (fun w => boundedRank capacity b w = none)).card = capacity%b := by
  have he : (Finset.range capacity).filter (fun w => boundedRank capacity b w = none) =
      Finset.Ico (capacity/b*b) capacity := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,bounded_rank_none,hb,true_and,not_lt]
    exact and_comm
  rw [he,Nat.card_Ico]
  have hd := Nat.mod_add_div capacity b
  rw [Nat.mul_comm b (capacity/b)] at hd
  omega

theorem rank_wide_retry_count (b : Nat) (hb : 0 < b ∧ b ≤ 2^64) :
    ((Finset.range (2^64)).filter (fun w => rankWide b (UInt64.ofNat w) = .retry)).card = 2^64%b := by
  have he : (Finset.range (2^64)).filter (fun w => rankWide b (UInt64.ofNat w) = .retry) =
      (Finset.range (2^64)).filter (fun w => boundedRank (2^64) b w = none) := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hw,h⟩
      rw [rank_wide_refines,rank_retry_iff] at h
      rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt hw] at h
      exact ⟨hw,(bounded_rank_none _ _ _).mpr (by omega)⟩
    · rintro ⟨hw,h⟩
      rw [rank_wide_refines,rank_retry_iff,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hw]
      have hn := (bounded_rank_none _ _ _).mp h
      exact ⟨hw,hb,by omega⟩
  rw [he,bounded_rank_retry_count _ _ hb.1]

end AxiomInfer.L4Campaign.Round95

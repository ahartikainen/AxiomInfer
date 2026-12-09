import AxiomInfer.Execution.Random
import AxiomInfer.Probability.Categorical
import Init.Data.UInt.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace AxiomInfer.Execution

/-- Rejection sampling from a single uniform word. Only a whole number of
complete residue blocks is used. A rejected word is a request for a new
random word at a NEW draw address, not a rejected MCMC proposal. -/
def boundedRank (capacity bound word : Nat) : Option Nat :=
  if 0 < bound ∧ word < capacity / bound * bound then some (word % bound) else none

theorem bounded_rank_success (capacity bound word r : Nat)
    (h : boundedRank capacity bound word = some r) :
    0 < bound ∧ word < capacity / bound * bound ∧ r = word % bound ∧ r < bound := by
  unfold boundedRank at h
  split at h
  next hc =>
    have he := Option.some.inj h
    exact ⟨hc.1, hc.2, he.symm, by rw [← he]; exact Nat.mod_lt _ hc.1⟩
  next => contradiction

theorem bounded_rank_none (capacity bound word : Nat) :
    boundedRank capacity bound word = none ↔ ¬ (0 < bound ∧ word < capacity / bound * bound) := by
  unfold boundedRank
  split <;> simp_all

theorem bounded_rank_in_capacity (capacity bound word r : Nat)
    (h : boundedRank capacity bound word = some r) : word < capacity :=
  lt_of_lt_of_le (bounded_rank_success capacity bound word r h).2.1 (Nat.div_mul_le_self _ _)

/-- Exact preimage of a successful rank. Every rank has the same number
of source words. The proof does not assume that a PRNG actually produces
independent uniform words. -/
def rankEmbedding (bound r : Nat) (hb : 0 < bound) : Nat ↪ Nat where
  toFun k := k * bound + r
  inj' := by
    intro a b h
    apply Nat.eq_of_mul_eq_mul_right hb
    exact Nat.add_right_cancel h

theorem bounded_rank_preimage (capacity bound r : Nat) (hb : 0 < bound) (hr : r < bound) :
    (Finset.range capacity).filter (fun w => boundedRank capacity bound w = some r) =
      (Finset.range (capacity/bound)).map (rankEmbedding bound r hb) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
  constructor
  · intro h
    have hs := bounded_rank_success capacity bound w r h.2
    refine ⟨w/bound, (Nat.div_lt_iff_lt_mul hb).2 hs.2.1, ?_⟩
    change w/bound*bound+r = w
    rw [hs.2.2.1, Nat.div_add_mod']
  · rintro ⟨k, hk, rfl⟩
    change k*bound+r < capacity ∧ boundedRank capacity bound (k*bound+r) = some r
    have hlim : k*bound+r < capacity/bound*bound := by
      calc
        k*bound+r < (k+1)*bound := by rw [Nat.succ_mul]; omega
        _ ≤ capacity/bound*bound := Nat.mul_le_mul_right _ (by omega)
    refine ⟨lt_of_lt_of_le hlim (Nat.div_mul_le_self _ _), ?_⟩
    simp [boundedRank, hb, hlim, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

theorem bounded_rank_count (capacity bound r : Nat) (hb : 0 < bound) (hr : r < bound) :
    ((Finset.range capacity).filter (fun w => boundedRank capacity bound w = some r)).card = capacity/bound := by
  rw [bounded_rank_preimage capacity bound r hb hr, Finset.card_map, Finset.card_range]

/-- A UInt64 word interface. Capacity is 2^64 in unbounded Nat, so it
never wraps to zero. Rejection is explicit even for bound > capacity. -/
def boundedRank64 (bound : Nat) (word : UInt64) : Option Nat := boundedRank (2^64) bound word.toNat

theorem bounded_rank64_sound (bound : Nat) (word : UInt64) (r : Nat)
    (h : boundedRank64 bound word = some r) : r < bound ∧ r = word.toNat % bound := by
  have hs := bounded_rank_success (2^64) bound word.toNat r h
  exact ⟨hs.2.2.2, hs.2.2.1⟩

/-- Mixed-radix pair codec with a checked finite-word envelope. It is a
building block for logical address packing, not a complete stream PRNG. -/
def packPair (radix high low : Nat) : Option UInt64 :=
  if low < radix ∧ high*radix+low < 2^64 then some (UInt64.ofNat (high*radix+low)) else none

theorem pack_pair_value (radix high low : Nat) (word : UInt64)
    (h : packPair radix high low = some word) :
    low < radix ∧ word.toNat = high*radix+low := by
  unfold packPair at h
  split at h
  next hc =>
    rw [← Option.some.inj h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc.2]
    exact ⟨hc.1, rfl⟩
  next => contradiction

theorem pack_pair_decode (radix high low : Nat) (word : UInt64)
    (h : packPair radix high low = some word) : word.toNat/radix = high ∧ word.toNat%radix = low := by
  obtain ⟨hl, hv⟩ := pack_pair_value radix high low word h
  have hr : 0 < radix := by omega
  rw [hv]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right low high hr, Nat.div_eq_of_lt hl, Nat.zero_add]
  · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]

theorem pack_pair_injective (radix h1 l1 h2 l2 : Nat) (w : UInt64)
    (h : packPair radix h1 l1 = some w) (h' : packPair radix h2 l2 = some w) :
    h1 = h2 ∧ l1 = l2 := by
  obtain ⟨hh, hl⟩ := pack_pair_decode radix h1 l1 w h
  obtain ⟨hh', hl'⟩ := pack_pair_decode radix h2 l2 w h'
  exact ⟨hh.symm.trans hh', hl.symm.trans hl'⟩

end AxiomInfer.Execution

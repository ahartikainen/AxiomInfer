import AxiomInfer.Execution.BoundedRandom
import AxiomInfer.Numerics.VectorInterval
import AxiomInfer.SMC.Weights

set_option autoImplicit false

namespace AxiomInfer.SMC

open AxiomInfer.Execution AxiomInfer.Probability AxiomInfer.Numerics

/-- Single accepted source word gives one categorical offspring. The
caller must request a fresh word on none, not substitute a particle. -/
def resampleWord (capacity : Nat) (ws : List Nat) (word : Nat) : Option Nat :=
  (boundedRank capacity ws.sum word).bind (selectRank ws)

theorem resample_word_sound (capacity : Nat) (ws : List Nat) (word i : Nat)
    (h : resampleWord capacity ws word = some i) : i < ws.length ∧ 0 < weightAt ws i := by
  unfold resampleWord at h
  cases hr : boundedRank capacity ws.sum word with
  | none => simp [hr] at h
  | some r =>
    have hs : selectRank ws r = some i := by simpa [hr] using h
    have hi := (select_rank_interval ws r i).mp hs
    exact ⟨hi.1, by omega⟩

/-- The preimage of an offspring is the disjoint union of the equally
sized preimages of its integer ranks. -/
theorem resample_word_preimage (capacity : Nat) (ws : List Nat) (i : Nat) :
    (Finset.range capacity).filter (fun w => resampleWord capacity ws w = some i) =
      ((Finset.range ws.sum).filter (fun r => selectRank ws r = some i)).biUnion
        (fun r => (Finset.range capacity).filter (fun w => boundedRank capacity ws.sum w = some r)) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
  constructor
  · intro h
    unfold resampleWord at h
    cases hr : boundedRank capacity ws.sum w with
    | none => simp [hr] at h
    | some r =>
      have hs := bounded_rank_success capacity ws.sum w r hr
      exact ⟨r,⟨hs.2.2.2, by simpa [hr] using h.2⟩, h.1, rfl⟩
  · rintro ⟨r,hr,hw,he⟩
    exact ⟨hw, by simp [resampleWord, he, hr.2]⟩

theorem resample_word_count (capacity : Nat) (ws : List Nat) (i : Nat)
    (hp : 0 < ws.sum) (hi : i < ws.length) :
    ((Finset.range capacity).filter (fun w => resampleWord capacity ws w = some i)).card =
      weightAt ws i * (capacity/ws.sum) := by
  rw [resample_word_preimage]
  have hd : (((Finset.range ws.sum).filter (fun r => selectRank ws r = some i)) : Set Nat).PairwiseDisjoint
      (fun r => (Finset.range capacity).filter (fun w => boundedRank capacity ws.sum w = some r)) := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have he := (Finset.mem_filter.mp hw).2
    have he' := (Finset.mem_filter.mp hw').2
    exact hne (Option.some.inj (he.symm.trans he'))
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ r ∈ (Finset.range ws.sum).filter (fun r => selectRank ws r = some i), capacity/ws.sum := by
      apply Finset.sum_congr rfl
      intro r hr
      exact bounded_rank_count capacity ws.sum r hp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = _ := by simp [select_rank_count ws i hi, Nat.mul_comm]

/-- Batched independent source words, with explicit per-particle success.
An ancestry buffer is not reused as a mutable source population. -/
def resampleBatch (capacity : Nat) (ws : List Nat) (words : List Nat) : List (Option Nat) :=
  words.map (resampleWord capacity ws)

theorem resample_batch_length (capacity : Nat) (ws words : List Nat) :
    (resampleBatch capacity ws words).length = words.length := by simp [resampleBatch]

theorem resample_batch_sound (capacity : Nat) (ws words : List Nat) (i : Nat)
    (h : some i ∈ resampleBatch capacity ws words) : i < ws.length ∧ 0 < weightAt ws i := by
  obtain ⟨w,_,hw⟩ := List.mem_map.mp h
  exact resample_word_sound capacity ws w i hw

/-- Enclose normalized real weights using a certified nonzero denominator.
No quantization is claimed: these are bounds on the exact probabilities. -/
def normalizedBox {n : Nat} (p : Nat) (ws : Fin n → RatInterval) (i : Fin n) : Option RatInterval :=
  (ws i).divPositive (vectorSum p n ws)

theorem normalized_box_sound {n : Nat} (p : Nat) (ws : Fin n → RatInterval) (w : Fin n → ℝ)
    (hw : ∀ i, Contains (ws i).real (w i)) (i : Fin n) (a : RatInterval)
    (h : normalizedBox p ws i = some a) : Contains a.real (normalize w i) :=
  rat_div_positive_sound _ _ _ _ _ (hw i) (vector_sum_sound p n ws w hw) h

end AxiomInfer.SMC

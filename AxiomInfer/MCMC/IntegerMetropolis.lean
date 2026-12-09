import AxiomInfer.MCMC.Metropolis
import AxiomInfer.Execution.BoundedRandom
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

namespace AxiomInfer.Finite

open AxiomInfer.Probability

/-- The extra single rank handles zero forward flux without a division
by zero. Under this convention a zero-flux proposal is rejected. -/
def acceptCapacity (a : Nat) : Nat := max 1 a

def integerAccept (a b r : Nat) : Option Bool :=
  if r < acceptCapacity a then some (decide (r < min a b)) else none

theorem integer_accept_total (a b r : Nat) (hr : r < acceptCapacity a) :
    ∃ z, integerAccept a b r = some z := by
  exact ⟨decide (r < min a b), by simp [integerAccept,hr]⟩

theorem integer_accept_true (a b r : Nat) : integerAccept a b r = some true ↔ r < min a b := by
  have hm : min a b ≤ acceptCapacity a := le_trans (min_le_left _ _) (le_max_right _ _)
  unfold integerAccept
  by_cases hr : r < acceptCapacity a
  · simp [hr]
  · simp [hr]
    omega

theorem integer_accept_count (a b : Nat) :
    ((Finset.range (acceptCapacity a)).filter (fun r => integerAccept a b r = some true)).card = min a b := by
  have he : (Finset.range (acceptCapacity a)).filter (fun r => integerAccept a b r = some true) =
      Finset.range (min a b) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, integer_accept_true]
    have hm : min a b ≤ acceptCapacity a := le_trans (min_le_left _ _) (le_max_right _ _)
    omega
  rw [he,Finset.card_range]

theorem integer_accept_probability (a b : Nat) :
    ((min a b : Nat) : ℝ) / (acceptCapacity a : ℝ) = acceptance (a : ℝ) (b : ℝ) := by
  by_cases ha : a = 0
  · simp [ha,acceptCapacity,acceptance]
  · have hp : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hc : acceptCapacity a = a := max_eq_right (by omega)
    rw [hc,acceptance,if_neg hp.ne']
    push_cast
    by_cases hab : b ≤ a
    · have hba : (b : ℝ) ≤ a := by exact_mod_cast hab
      rw [min_eq_right hba,min_eq_right ((div_le_iff₀ hp).2 (by simpa using hba))]
    · have hba : (a : ℝ) ≤ b := by exact_mod_cast (le_of_not_ge hab)
      rw [min_eq_left hba, min_eq_left ((le_div_iff₀ hp).2 (by simpa using hba)),div_self hp.ne']

/-- Every proposal row has the same positive integer normalizer. Rational
proposal matrices can be represented by clearing a common denominator.
The structure does not require the matrix to be symmetric. -/
structure IntegerProposal (n : Nat) where
  mass : Fin n → Fin n → Nat
  total : Nat
  positive : 0 < total
  row_sum : ∀ x, (∑ y, mass x y) = total

noncomputable def IntegerProposal.kernel {n : Nat} (Q : IntegerProposal n) : Kernel (Fin n) where
  mass x y := (Q.mass x y : ℝ)/(Q.total : ℝ)
  nonneg x y := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  row_sum x := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Q.row_sum x]
    exact div_self (by exact_mod_cast Q.positive.ne')

def proposalList {n : Nat} (Q : IntegerProposal n) (x : Fin n) : List Nat := List.ofFn (Q.mass x)

theorem proposal_list_sum {n : Nat} (Q : IntegerProposal n) (x : Fin n) : (proposalList Q x).sum = Q.total := by
  rw [proposalList, List.sum_ofFn, Q.row_sum]

theorem proposal_weight {n : Nat} (Q : IntegerProposal n) (x y : Fin n) : weightAt (proposalList Q x) y.val = Q.mass x y := by
  simp [weightAt,proposalList,List.getElem?_ofFn,y.isLt]

/-- Conditional draw of a candidate from an ideal uniform integer rank.
The bounded word mapping is available independently. -/
def propose {n : Nat} (Q : IntegerProposal n) (x : Fin n) (rank : Nat) : Option (Fin n) :=
  match selectRank (proposalList Q x) rank with
  | none => none
  | some i => if h : i < n then some ⟨i,h⟩ else none

theorem propose_iff {n : Nat} (Q : IntegerProposal n) (x y : Fin n) (r : Nat) :
    propose Q x r = some y ↔ selectRank (proposalList Q x) r = some y.val := by
  unfold propose
  cases hs : selectRank (proposalList Q x) r with
  | none => simp
  | some i =>
    by_cases hi : i < n
    · simp [hi,Fin.ext_iff]
    · have hne : i ≠ y.val := by intro he; exact hi (he ▸ y.isLt)
      simp [hi,hne]

theorem propose_total {n : Nat} (Q : IntegerProposal n) (x : Fin n) (r : Nat) (hr : r < Q.total) :
    ∃ y, propose Q x r = some y := by
  have ht : r < (proposalList Q x).sum := by rwa [proposal_list_sum]
  obtain ⟨i,hi,hl,_⟩ := select_rank_total (proposalList Q x) r ht
  have hn : i < n := by simpa [proposalList] using hl
  exact ⟨⟨i,hn⟩, (propose_iff Q x ⟨i,hn⟩ r).2 hi⟩

theorem propose_count {n : Nat} (Q : IntegerProposal n) (x y : Fin n) :
    ((Finset.range Q.total).filter (fun r => propose Q x r = some y)).card = Q.mass x y := by
  have he : (Finset.range Q.total).filter (fun r => propose Q x r = some y) =
      (Finset.range (proposalList Q x).sum).filter (fun r => selectRank (proposalList Q x) r = some y.val) := by
    ext r
    simp [proposal_list_sum,propose_iff]
  rw [he,select_rank_count,proposal_weight]
  simpa [proposalList] using y.isLt

def flux {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n) : Nat := w x * Q.mass x y

/-- Executable transition with exact integer operations. The random-input
contract is a uniform proposal rank and, conditional on the selected
candidate, an independent uniform acceptance rank. Any invalid rank is
an error (none), not a rejection of the proposed state. -/
def integerStep {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x : Fin n)
    (proposalRank : Nat) (acceptRank : Fin n → Nat) : Option (Fin n) :=
  match propose Q x proposalRank with
  | none => none
  | some y => match integerAccept (flux w Q x y) (flux w Q y x) (acceptRank y) with
    | none => none
    | some a => some (if a then y else x)

theorem integer_step_total {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x : Fin n)
    (r : Nat) (s : Fin n → Nat) (hr : r < Q.total)
    (hs : ∀ y, s y < acceptCapacity (flux w Q x y)) : ∃ z, integerStep w Q x r s = some z := by
  obtain ⟨y,hy⟩ := propose_total Q x r hr
  obtain ⟨a,ha⟩ := integer_accept_total (flux w Q x y) (flux w Q y x) (s y) (hs y)
  exact ⟨if a then y else x,by simp [integerStep,hy,ha]⟩

theorem integer_step_move_iff {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n)
    (r : Nat) (s : Fin n → Nat) (hne : x ≠ y) :
    integerStep w Q x r s = some y ↔ propose Q x r = some y ∧ s y < min (flux w Q x y) (flux w Q y x) := by
  unfold integerStep
  cases hp : propose Q x r with
  | none => simp
  | some z =>
    cases ha : integerAccept (flux w Q x z) (flux w Q z x) (s z) with
    | none =>
      simp only [ha, reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl,hs⟩
      rw [(integer_accept_true _ _ _).2 hs] at ha
      contradiction
    | some a =>
      cases a with
      | false =>
        simp only [ha, Bool.false_eq_true, ite_false, Option.some.injEq, hne, false_iff]
        rintro ⟨rfl,hs⟩
        rw [(integer_accept_true _ _ _).2 hs] at ha
        contradiction
      | true =>
        have ht := (integer_accept_true _ _ _).1 ha
        simp only [ha, ite_true, Option.some.injEq]
        constructor
        · intro he; subst z; exact ⟨rfl,ht⟩
        · exact fun h => h.1

/-- The actual off-diagonal probability derived from the exact integer
rank counts. This equals the previously proven real MH probability;
valid rank inputs always return a state, so holding is the complement. -/
theorem integer_offdiag_refines {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n) (hne : x ≠ y) :
    ((Q.mass x y : ℝ)/(Q.total : ℝ)) *
      (((min (flux w Q x y) (flux w Q y x) : Nat) : ℝ)/(acceptCapacity (flux w Q x y) : ℝ)) =
      offDiag (fun z => (w z : ℝ)) Q.kernel x y := by
  rw [integer_accept_probability,offDiag,if_neg hne]
  change (Q.mass x y : ℝ)/(Q.total : ℝ) * acceptance (flux w Q x y : ℝ) (flux w Q y x : ℝ) =
    (Q.mass x y : ℝ)/(Q.total : ℝ) * acceptance
      ((w x : ℝ)*((Q.mass x y : ℝ)/(Q.total : ℝ))) ((w y : ℝ)*((Q.mass y x : ℝ)/(Q.total : ℝ)))
  have ht : (Q.total : ℝ) ≠ 0 := by exact_mod_cast Q.positive.ne'
  unfold flux
  push_cast
  have hs : ∀ a b : ℝ, acceptance (a/(Q.total : ℝ)) (b/(Q.total : ℝ)) = acceptance a b := by
    intro a b
    by_cases ha : a = 0
    · simp [ha,acceptance]
    · rw [acceptance,if_neg (div_ne_zero ha ht),acceptance,if_neg ha]
      congr 1
      field_simp
  have ha : (w x : ℝ)*((Q.mass x y : ℝ)/(Q.total : ℝ)) = ((w x : ℝ)*(Q.mass x y : ℝ))/(Q.total : ℝ) := by ring
  have hb : (w y : ℝ)*((Q.mass y x : ℝ)/(Q.total : ℝ)) = ((w y : ℝ)*(Q.mass y x : ℝ))/(Q.total : ℝ) := by ring
  rw [ha,hb,hs]

/-- Conditional finite-source event probabilities, using the exact counts
of uniform proposal ranks and uniform acceptance ranks. The acceptance
source is conditional on the selected candidate, as in integerStep. -/
noncomputable def rankMoveMass {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n) : ℝ :=
  if x = y then 0 else
    (((Finset.range Q.total).filter (fun r => propose Q x r = some y)).card : ℝ) / Q.total *
    (((Finset.range (acceptCapacity (flux w Q x y))).filter
      (fun r => integerAccept (flux w Q x y) (flux w Q y x) r = some true)).card : ℝ) /
      acceptCapacity (flux w Q x y)

theorem rank_move_mass_eq {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n) :
    rankMoveMass w Q x y = offDiag (fun z => (w z : ℝ)) Q.kernel x y := by
  by_cases h : x = y
  · simp [rankMoveMass,offDiag,h]
  · rw [rankMoveMass,if_neg h,propose_count,integer_accept_count,← integer_offdiag_refines w Q x y h]
    ring

/-- Totality of integerStep and integer_step_move_iff identify the holding
mass as the complement of the off-diagonal events. -/
noncomputable def rankMass {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n) : ℝ :=
  rankMoveMass w Q x y + if x = y then 1-(∑ z, rankMoveMass w Q x z) else 0

theorem rank_mass_eq {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) (x y : Fin n) :
    rankMass w Q x y = (metropolis (fun z => (w z : ℝ)) (fun z => Nat.cast_nonneg _) Q.kernel).mass x y := by
  unfold rankMass metropolis
  simp only [rank_move_mass_eq]

noncomputable def rankKernel {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) : Kernel (Fin n) where
  mass := rankMass w Q
  nonneg x y := by rw [rank_mass_eq]; exact Kernel.nonneg _ x y
  row_sum x := by simp only [rank_mass_eq]; exact Kernel.row_sum _ x

theorem rank_kernel_balance {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) :
    DetailedBalance (fun z => (w z : ℝ)) (rankKernel w Q) := by
  intro x y
  change (w x : ℝ)*rankMass w Q x y = (w y : ℝ)*rankMass w Q y x
  rw [rank_mass_eq,rank_mass_eq]
  exact metropolis_balance _ (fun z => Nat.cast_nonneg _) Q.kernel x y

theorem rank_kernel_invariant {n : Nat} (w : Fin n → Nat) (Q : IntegerProposal n) :
    Invariant (fun z => (w z : ℝ)) (rankKernel w Q) :=
  balance_implies_invariant _ _ (rank_kernel_balance w Q)

end AxiomInfer.Finite

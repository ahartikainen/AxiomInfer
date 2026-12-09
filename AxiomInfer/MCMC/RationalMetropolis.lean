import AxiomInfer.MCMC.IntegerMetropolis
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
namespace AxiomInfer.Finite

/-- Use a common exact positive denominator for the whole finite table.
This deliberately favors a simple exact reference over a potentially
smaller least common multiple. -/
def commonDenominator {S : Type*} [Fintype S] (w : S -> ℚ) : Nat := ∏ i,(w i).den

def scaledNumerator {S : Type*} [Fintype S] [DecidableEq S] (w : S -> ℚ) (i : S) : Nat :=
  (w i).num.toNat * ∏ j ∈ Finset.univ.erase i,(w j).den

theorem common_denominator_positive {S : Type*} [Fintype S] (w : S -> ℚ) : 0 < commonDenominator w :=
  Finset.prod_pos (fun i _ => (w i).den_pos)

theorem scaled_numerator_eq {S : Type*} [Fintype S] [DecidableEq S] (w : S -> ℚ)
    (hw : ∀ i, 0 ≤ w i) (i : S) : (scaledNumerator w i : ℝ) = (commonDenominator w : ℝ)*(w i : ℝ) := by
  have hn : 0 ≤ (w i).num := Rat.num_nonneg.mpr (hw i)
  have hd : ((w i).den : ℝ) ≠ 0 := by exact_mod_cast (w i).den_ne_zero
  have hD := Finset.prod_erase_mul Finset.univ (fun j => (w j).den) (Finset.mem_univ i)
  have hcast : ((w i).num.toNat : ℝ) = ((w i).num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  unfold commonDenominator scaledNumerator
  rw [← hD]
  push_cast
  rw [hcast,Rat.cast_def]
  field_simp
  <;> ring

/-- Exact common-denominator realization of a rational proposal matrix.
Every row is checked to sum to one in rational arithmetic. -/
structure RationalProposal (n : Nat) where
  mass : Fin n -> Fin n -> ℚ
  nonneg : ∀ x y, 0 ≤ mass x y
  row_sum : ∀ x, (∑ y,mass x y) = 1

def RationalProposal.table {n : Nat} (Q : RationalProposal n) (xy : Fin n × Fin n) : ℚ := Q.mass xy.1 xy.2

def rationalProposalInteger {n : Nat} (Q : RationalProposal n) : IntegerProposal n where
  mass x y := scaledNumerator Q.table (x,y)
  total := commonDenominator Q.table
  positive := common_denominator_positive _
  row_sum x := by
    have he (y : Fin n) := scaled_numerator_eq Q.table (fun xy => Q.nonneg xy.1 xy.2) (x,y)
    have hs : ((∑ y,scaledNumerator Q.table (x,y) : Nat) : ℝ) = (commonDenominator Q.table : ℝ) := by
      push_cast
      simp_rw [he]
      rw [← Finset.mul_sum]
      have hr : (∑ y,(Q.mass x y : ℝ)) = 1 := by
        have hh : ((∑ y,Q.mass x y : ℚ) : ℝ) = 1 := by exact_mod_cast Q.row_sum x
        push_cast at hh
        exact hh
      change (commonDenominator Q.table : ℝ)*(∑ y,(Q.mass x y : ℝ)) = _
      rw [hr,mul_one]
    exact_mod_cast hs

theorem rational_proposal_refines {n : Nat} (Q : RationalProposal n) (x y : Fin n) :
    (rationalProposalInteger Q).kernel.mass x y = (Q.mass x y : ℝ) := by
  change (scaledNumerator Q.table (x,y) : ℝ)/(commonDenominator Q.table : ℝ) = _
  rw [scaled_numerator_eq Q.table (fun xy => Q.nonneg xy.1 xy.2)]
  have hd : (commonDenominator Q.table : ℝ) ≠ 0 := by exact_mod_cast (common_denominator_positive Q.table).ne'
  change (commonDenominator Q.table : ℝ)*(Q.mass x y : ℝ)/(commonDenominator Q.table : ℝ) = _
  field_simp

/-- Exact rational-target finite MH transition, executable using arbitrary
precision integer ranks. No real-to-float rounding or weight quantization. -/
def rationalMH {n : Nat} (w : Fin n -> ℚ) (Q : RationalProposal n) (x : Fin n)
    (r : Nat) (s : Fin n -> Nat) : Option (Fin n) :=
  integerStep (scaledNumerator w) (rationalProposalInteger Q) x r s

theorem rational_mh_balance {n : Nat} (w : Fin n -> ℚ) (hw : ∀ x, 0 ≤ w x) (Q : RationalProposal n) :
    DetailedBalance (fun x => (w x : ℝ)) (rankKernel (scaledNumerator w) (rationalProposalInteger Q)) := by
  intro x y
  have h := rank_kernel_balance (scaledNumerator w) (rationalProposalInteger Q) x y
  dsimp only at h ⊢
  rw [scaled_numerator_eq w hw x,scaled_numerator_eq w hw y] at h
  have hd : (commonDenominator w : ℝ) ≠ 0 := by exact_mod_cast (common_denominator_positive w).ne'
  exact mul_left_cancel₀ hd (by simpa only [mul_assoc] using h)

theorem rational_mh_invariant {n : Nat} (w : Fin n -> ℚ) (hw : ∀ x, 0 ≤ w x) (Q : RationalProposal n) :
    Invariant (fun x => (w x : ℝ)) (rankKernel (scaledNumerator w) (rationalProposalInteger Q)) :=
  balance_implies_invariant _ _ (rational_mh_balance w hw Q)

/-- Reject malformed target tables explicitly. In particular, negative
rational weights must not silently become zero through Int.toNat. -/
def checkedRationalMH {n : Nat} (w : Fin n -> ℚ) (Q : RationalProposal n) (x : Fin n)
    (r : Nat) (s : Fin n -> Nat) : Option (Fin n) :=
  if (∀ i, 0 ≤ w i) ∧ 0 < ∑ i,w i then rationalMH w Q x r s else none

theorem checked_rational_mh_valid {n : Nat} (w : Fin n -> ℚ) (Q : RationalProposal n) (x y : Fin n)
    (r : Nat) (s : Fin n -> Nat) (h : checkedRationalMH w Q x r s = some y) :
    (∀ i, 0 ≤ w i) ∧ 0 < (∑ i,w i) ∧ rationalMH w Q x r s = some y := by
  unfold checkedRationalMH at h
  split at h
  next hv => exact ⟨ hv.1,hv.2,h ⟩
  next => contradiction

theorem rational_mh_total {n : Nat} (w : Fin n -> ℚ) (Q : RationalProposal n) (x : Fin n)
    (r : Nat) (s : Fin n -> Nat) (hr : r < (rationalProposalInteger Q).total)
    (hs : ∀ y,s y < acceptCapacity (flux (scaledNumerator w) (rationalProposalInteger Q) x y)) :
    ∃ y,rationalMH w Q x r s = some y := integer_step_total _ _ _ _ _ hr hs

theorem acceptance_scale_positive (c a b : ℝ) (hc : 0 < c) : acceptance (c*a) (c*b) = acceptance a b := by
  by_cases ha : a = 0
  · simp [ha,acceptance]
  · rw [acceptance,if_neg (mul_ne_zero hc.ne' ha),acceptance,if_neg ha]
    congr 1
    field_simp

theorem offdiag_scale_positive {S : Type*} [Fintype S] [DecidableEq S]
    (w : S -> ℝ) (Q : Kernel S) (c : ℝ) (hc : 0 < c) (x y : S) :
    offDiag (fun z => c*w z) Q x y = offDiag w Q x y := by
  unfold offDiag
  by_cases h : x = y
  · simp [h]
  · simp only [h,if_false,← mul_assoc]
    have he (z t : S) : c*w z*Q.mass z t = c*(w z*Q.mass z t) := by ring
    rw [he x y,he y x,acceptance_scale_positive _ _ _ hc]

theorem rational_mh_mass_refines {n : Nat} (w : Fin n -> ℚ) (hw : ∀ x, 0 ≤ w x)
    (Q : RationalProposal n) (x y : Fin n) :
    (rankKernel (scaledNumerator w) (rationalProposalInteger Q)).mass x y =
      (metropolis (fun i => (w i : ℝ)) (fun i => by exact_mod_cast hw i) (rationalProposalInteger Q).kernel).mass x y := by
  change rankMass (scaledNumerator w) (rationalProposalInteger Q) x y = _
  rw [rank_mass_eq]
  have he : (fun i => (scaledNumerator w i : ℝ)) = (fun i => (commonDenominator w : ℝ)*(w i : ℝ)) := by
    funext i; exact scaled_numerator_eq w hw i
  have hc : (0 : ℝ) < commonDenominator w := by exact_mod_cast common_denominator_positive w
  unfold metropolis
  dsimp only
  simp_rw [he,offdiag_scale_positive _ _ _ hc]

end AxiomInfer.Finite

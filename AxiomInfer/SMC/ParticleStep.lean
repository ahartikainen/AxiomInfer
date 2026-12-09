import AxiomInfer.MCMC.IntegerMetropolis
import AxiomInfer.SMC.FeynmanKac
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.BigOperators

set_option autoImplicit false
namespace AxiomInfer.SMC

open AxiomInfer.Finite

/-- Independent multinomial ancestor ranks followed by independent
mutation ranks. Both rank bounds are fixed by the input population and
kernel, not by an outcome-dependent failure policy. -/
def ancestorProposal {n : Nat} (w : Fin n → Nat) (hw : 0 < ∑ i,w i) : IntegerProposal n where
  mass _ j := w j
  total := ∑ j,w j
  positive := hw
  row_sum _ := rfl

def offspringStep {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (slot : Fin n) (r s : Nat) : Option (Fin d) :=
  (propose A slot r).bind (fun j => propose Q (pop j) s)

theorem offspring_total {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (i : Fin n) (r s : Nat) (hr : r < A.total) (hs : s < Q.total) :
    ∃ y, offspringStep A Q pop i r s = some y := by
  obtain ⟨j,hj⟩ := propose_total A i r hr
  obtain ⟨y,hy⟩ := propose_total Q (pop j) s hs
  exact ⟨y,by simp [offspringStep,hj,hy]⟩

/-- The actual pair-of-ranks preimage, partitioned by selected ancestor. -/
theorem offspring_preimage {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (i : Fin n) (y : Fin d) :
    ((Finset.range A.total ×ˢ Finset.range Q.total).filter
      (fun rs => offspringStep A Q pop i rs.1 rs.2 = some y)) =
    Finset.univ.biUnion (fun j : Fin n =>
      (Finset.range A.total).filter (fun r => propose A i r = some j) ×ˢ
      (Finset.range Q.total).filter (fun s => propose Q (pop j) s = some y)) := by
  ext rs
  rcases rs with ⟨r,s⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_biUnion,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨hr,hs⟩,he⟩
    cases ha : propose A i r with
    | none => simp [offspringStep,ha] at he
    | some j => exact ⟨j,⟨hr,rfl⟩,⟨hs,by simpa [offspringStep,ha] using he⟩⟩
  · rintro ⟨j,⟨hr,ha⟩,⟨hs,hm⟩⟩
    exact ⟨⟨hr,hs⟩,by simp [offspringStep,ha,hm]⟩

theorem offspring_count {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (i : Fin n) (y : Fin d) :
    ((Finset.range A.total ×ˢ Finset.range Q.total).filter
      (fun rs => offspringStep A Q pop i rs.1 rs.2 = some y)).card = ∑ j,A.mass i j*Q.mass (pop j) y := by
  rw [offspring_preimage]
  have hd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => (Finset.range A.total).filter (fun r => propose A i r = some j) ×ˢ
        (Finset.range Q.total).filter (fun s => propose Q (pop j) s = some y)) := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro rs hj hk
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hk).1).2
    exact hne (Option.some.inj (h1.symm.trans h2))
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_product,propose_count,propose_count]

noncomputable def offspringMass {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (i : Fin n) (y : Fin d) : ℝ :=
  (((Finset.range A.total ×ˢ Finset.range Q.total).filter
    (fun rs => offspringStep A Q pop i rs.1 rs.2 = some y)).card : ℝ) / (A.total*Q.total : Nat)

theorem offspring_mass_eq {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (i : Fin n) (y : Fin d) :
    offspringMass A Q pop i y = ∑ j,A.kernel.mass i j*Q.kernel.mass (pop j) y := by
  rw [offspringMass,offspring_count]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [IntegerProposal.kernel]
  ring

/-- Exact rational evidence increment for an equally weighted population.
A zero-weight population is explicitly invalid for resampling. -/
def populationFactor {n : Nat} (w : Fin n → Nat) : ℚ := (∑ i,(w i : ℚ))/(n : ℚ)

noncomputable def empirical {n d : Nat} (pop : Fin n → Fin d) (x : Fin d) : ℝ :=
  (∑ i, if pop i = x then (1 : ℝ) else 0)/(n : ℝ)

theorem empirical_weighted_sum {n d : Nat} (pop : Fin n → Fin d) (f : Fin d → ℝ) :
    (∑ x, empirical pop x*f x) = (∑ i,f (pop i))/(n : ℝ) := by
  unfold empirical
  simp only [div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

/-- The numerical stage is completely exact over integer rank inputs and
rational evidence factors. The weighted offspring marginal satisfies the
Feynman-Kac identity for the actual rank-pair transition. -/
theorem particle_factor_mass {n d : Nat} (pop : Fin n → Fin d) (g : Fin d → Nat)
    (Q : IntegerProposal d) (hw : 0 < ∑ j,g (pop j)) (i : Fin n) (y : Fin d) :
    (populationFactor (g ∘ pop) : ℝ)*offspringMass (ancestorProposal (g ∘ pop) hw) Q pop i y =
    fkStep (empirical pop) (fun x => (g x : ℝ)) Q.kernel y := by
  rw [offspring_mass_eq]
  have ht : (∑ j,(g (pop j) : ℝ)) ≠ 0 := by
    exact_mod_cast hw.ne'
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  unfold populationFactor fkStep
  push_cast
  simp only [Function.comp_apply,IntegerProposal.kernel,ancestorProposal,Nat.cast_sum]
  rw [Finset.mul_sum]
  have he := empirical_weighted_sum pop (fun x => (g x : ℝ)*((Q.mass x y : ℝ)/Q.total))
  have hr : (∑ x, empirical pop x * (g x : ℝ) * ((Q.mass x y : ℝ)/Q.total)) =
      (∑ j,(g (pop j) : ℝ)*((Q.mass (pop j) y : ℝ)/Q.total))/(n : ℝ) := by
    simpa only [mul_assoc] using he
  rw [hr]
  conv_rhs => rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [ht,hn]
  <;> ring

/-- The implementation is a pure, simultaneous population update.
Invalid rank inputs are not treated as unchanged particles. -/
def particleBatch {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (ancestors mutations : Fin n → Nat) : Option (Fin n → Fin d) :=
  let result := fun i => offspringStep A Q pop i (ancestors i) (mutations i)
  if h : ∀ i, (result i).isSome then some (fun i => (result i).get (h i)) else none

theorem particle_batch_total {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (ancestors mutations : Fin n → Nat)
    (ha : ∀ i, ancestors i < A.total) (hm : ∀ i, mutations i < Q.total) :
    ∃ out, particleBatch A Q pop ancestors mutations = some out := by
  unfold particleBatch
  dsimp only
  have hs : ∀ i, (offspringStep A Q pop i (ancestors i) (mutations i)).isSome := by
    intro i
    obtain ⟨y,hy⟩ := offspring_total A Q pop i _ _ (ha i) (hm i)
    simp [hy]
  rw [dif_pos hs]
  exact ⟨_,rfl⟩

theorem particle_batch_refines {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n → Fin d) (ancestors mutations : Fin n → Nat)
    (h : particleBatch A Q pop ancestors mutations = some out) (i : Fin n) :
    offspringStep A Q pop i (ancestors i) (mutations i) = some (out i) := by
  unfold particleBatch at h
  dsimp only at h
  split at h
  next hs =>
    rw [← Option.some.inj h]
    exact (Option.some_get (hs i)).symm
  next => contradiction

end AxiomInfer.SMC

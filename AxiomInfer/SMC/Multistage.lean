import AxiomInfer.SMC.ParticleStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
namespace AxiomInfer.SMC

open AxiomInfer.Finite

/-- Independent offspring coordinates, as required by the logical rank
source. The law below is not asserted for an arbitrary PRNG. -/
noncomputable def independentMass {n d : Nat} (p : Fin n → Fin d → ℝ)
    (out : Fin n → Fin d) : ℝ := ∏ i,p i (out i)

theorem independent_mass_total {n d : Nat} (p : Fin n → Fin d → ℝ)
    (hp : ∀ i, (∑ y,p i y) = 1) : (∑ out : Fin n → Fin d, independentMass p out) = 1 := by
  unfold independentMass
  rw [← Fintype.prod_sum]
  simp [hp]

theorem independent_mass_marginal {n d : Nat} (p : Fin n → Fin d → ℝ)
    (hp : ∀ i, (∑ y,p i y) = 1) (i : Fin n) (y : Fin d) :
    (∑ out : Fin n → Fin d, independentMass p out * (if out i = y then 1 else 0)) = p i y := by
  let q : Fin n → Fin d → ℝ := fun j x => if j = i then if x = y then p j x else 0 else p j x
  have he (out : Fin n → Fin d) : independentMass p out * (if out i = y then 1 else 0) = ∏ j,q j (out j) := by
    by_cases h : out i = y
    · simp only [h,if_true,mul_one,independentMass]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp [q,h]
      · simp [q,hj]
    · simp only [h,if_false,mul_zero]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [q,h]
  calc
    _ = ∑ out : Fin n → Fin d, ∏ j,q j (out j) := Finset.sum_congr rfl (fun out _ => he out)
    _ = ∏ j, ∑ x,q j x := (Fintype.prod_sum q).symm
    _ = p i y := by
      rw [Finset.prod_eq_single i]
      · simp [q]
      · intro j _ hj; simpa [q,hj] using hp j
      · simp

theorem independent_empirical_mean {n d : Nat} (p : Fin n → Fin d → ℝ)
    (hp : ∀ i, (∑ y,p i y) = 1) (y : Fin d) :
    (∑ out : Fin n → Fin d, independentMass p out * empirical out y) = (∑ i,p i y)/(n : ℝ) := by
  unfold empirical
  simp only [← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact independent_mass_marginal p hp i y

theorem offspring_mass_total {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop : Fin n → Fin d) (i : Fin n) : (∑ y,offspringMass A Q pop i y) = 1 := by
  simp only [offspring_mass_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Q.kernel.row_sum,mul_one,A.kernel.row_sum]

/-- Deterministic stage schedule, strictly positive integer potentials.
Zero potentials need a separate extinction convention. -/
structure FiniteStage (d : Nat) where
  potential : Fin d → Nat
  positive : ∀ x, 0 < potential x
  mutation : IntegerProposal d

theorem stage_weight_positive {n d : Nat} (hn : 0 < n) (stage : FiniteStage d) (pop : Fin n → Fin d) :
    0 < ∑ i,stage.potential (pop i) := by
  exact lt_of_lt_of_le (stage.positive (pop ⟨0,hn⟩))
    (Finset.single_le_sum (fun j _ => Nat.zero_le (stage.potential (pop j))) (Finset.mem_univ (⟨0,hn⟩ : Fin n)))

def stageAncestors {n d : Nat} (hn : 0 < n) (stage : FiniteStage d) (pop : Fin n → Fin d) : IntegerProposal n :=
  ancestorProposal (fun i => stage.potential (pop i)) (stage_weight_positive hn stage pop)

/-- Product of actual rank-derived offspring marginals. Independent valid
uniform rank pairs in each slot yield this product law. -/
noncomputable def stageMass {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (pop out : Fin n → Fin d) : ℝ :=
  independentMass (offspringMass (stageAncestors hn stage pop) stage.mutation pop) out

theorem stage_mass_total {n d : Nat} (hn : 0 < n) (stage : FiniteStage d) (pop : Fin n → Fin d) :
    (∑ out,stageMass hn stage pop out) = 1 :=
  independent_mass_total _ (offspring_mass_total _ _ _)

theorem stage_project_identity {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (pop : Fin n → Fin d) (y : Fin d) :
    (populationFactor (fun i => stage.potential (pop i)) : ℝ) * (∑ out,stageMass hn stage pop out * empirical out y) =
      fkStep (empirical pop) (fun x => (stage.potential x : ℝ)) stage.mutation.kernel y := by
  unfold stageMass
  rw [independent_empirical_mean _ (offspring_mass_total _ _ _)]
  rw [← mul_div_assoc,Finset.mul_sum]
  have he (i : Fin n) := particle_factor_mass pop stage.potential stage.mutation (stage_weight_positive hn stage pop) i y
  change ((∑ i, (populationFactor (fun j => stage.potential (pop j)) : ℝ) *
    offspringMass (stageAncestors hn stage pop) stage.mutation pop i y)/(n : ℝ)) = _
  have hh : (∑ i, (populationFactor (fun j => stage.potential (pop j)) : ℝ) *
    offspringMass (stageAncestors hn stage pop) stage.mutation pop i y) =
      ∑ _i : Fin n, fkStep (empirical pop) (fun x => (stage.potential x : ℝ)) stage.mutation.kernel y := by
    apply Finset.sum_congr rfl
    intro i _
    exact he i
  rw [hh]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn']

/-- A weighted mass over populations tracks the expectation of the
unnormalized empirical measure (probability times the evidence product). -/
noncomputable def weightedAdvance {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (mass : (Fin n → Fin d) → ℝ) (out : Fin n → Fin d) : ℝ :=
  ∑ pop, mass pop * (populationFactor (fun i => stage.potential (pop i)) : ℝ) * stageMass hn stage pop out

noncomputable def projectPopulation {n d : Nat} (mass : (Fin n → Fin d) → ℝ) (y : Fin d) : ℝ :=
  ∑ pop, mass pop * empirical pop y

theorem weighted_advance_projects {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (mass : (Fin n → Fin d) → ℝ) :
    projectPopulation (weightedAdvance hn stage mass) =
      fkStep (projectPopulation mass) (fun x => (stage.potential x : ℝ)) stage.mutation.kernel := by
  funext y
  unfold projectPopulation weightedAdvance
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ pop, mass pop * ((populationFactor (fun i => stage.potential (pop i)) : ℝ) *
        (∑ out,stageMass hn stage pop out * empirical out y)) := by
      apply Finset.sum_congr rfl
      intro pop _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro out _
      ring
    _ = ∑ pop, mass pop * fkStep (empirical pop) (fun x => (stage.potential x : ℝ)) stage.mutation.kernel y := by
      simp_rw [stage_project_identity hn stage]
    _ = _ := by
      unfold fkStep
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro pop _
      ring

noncomputable def weightedRun {n d : Nat} (hn : 0 < n) : List (FiniteStage d) →
    ((Fin n → Fin d) → ℝ) → ((Fin n → Fin d) → ℝ)
  | [], mass => mass
  | stage::rest,mass => weightedRun hn rest (weightedAdvance hn stage mass)

noncomputable def fkRun {d : Nat} : List (FiniteStage d) → (Fin d → ℝ) → (Fin d → ℝ)
  | [], w => w
  | stage::rest,w => fkRun rest (fkStep w (fun x => (stage.potential x : ℝ)) stage.mutation.kernel)

theorem weighted_run_projects {n d : Nat} (hn : 0 < n) (stages : List (FiniteStage d))
    (mass : (Fin n → Fin d) → ℝ) :
    projectPopulation (weightedRun hn stages mass) = fkRun stages (projectPopulation mass) := by
  induction stages generalizing mass with
  | nil => rfl
  | cons stage rest ih => rw [weightedRun,ih,weighted_advance_projects,fkRun]

theorem empirical_total {n d : Nat} (hn : 0 < n) (pop : Fin n → Fin d) :
    (∑ y,empirical pop y) = 1 := by
  have he := empirical_weighted_sum pop (fun _ => (1 : ℝ))
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [hn'] using he

theorem project_total {n d : Nat} (hn : 0 < n) (mass : (Fin n → Fin d) → ℝ) :
    (∑ y,projectPopulation mass y) = ∑ pop,mass pop := by
  unfold projectPopulation
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,empirical_total hn,mul_one]

/-- Complete multistage evidence expectation for the finite rank model,
provided the initial population's empirical mean is the target initial law. -/
theorem multistage_evidence_unbiased {n d : Nat} (hn : 0 < n) (stages : List (FiniteStage d))
    (initial : (Fin n → Fin d) → ℝ) (w : Fin d → ℝ) (h : projectPopulation initial = w) :
    (∑ pop,weightedRun hn stages initial pop) = ∑ y,fkRun stages w y := by
  rw [← project_total hn,weighted_run_projects,h]

/-- The actual run carries an exact rational evidence product, not a
normalized weight or a floating logarithm mislabeled as evidence. -/
structure ParticleState (n d : Nat) where
  pop : Fin n -> Fin d
  evidence : ℚ

structure ParticleRanks (n : Nat) where
  ancestor : Fin n -> Nat
  mutation : Fin n -> Nat

def particleStage {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (s : ParticleState n d) (r : ParticleRanks n) : Option (ParticleState n d) :=
  (particleBatch (stageAncestors hn stage s.pop) stage.mutation s.pop r.ancestor r.mutation).map
    (fun out => ⟨ out,s.evidence*populationFactor (fun i => stage.potential (s.pop i)) ⟩)

theorem particle_stage_total {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (s : ParticleState n d) (r : ParticleRanks n)
    (ha : ∀ i, r.ancestor i < (stageAncestors hn stage s.pop).total)
    (hm : ∀ i, r.mutation i < stage.mutation.total) :
    ∃ out, particleStage hn stage s r = some out := by
  obtain ⟨ pop,hp ⟩ := particle_batch_total (stageAncestors hn stage s.pop) stage.mutation s.pop r.ancestor r.mutation ha hm
  refine ⟨⟨pop,s.evidence*populationFactor (fun i => stage.potential (s.pop i))⟩,?_⟩
  simp [particleStage,hp]

theorem particle_stage_refines {n d : Nat} (hn : 0 < n) (stage : FiniteStage d)
    (s out : ParticleState n d) (r : ParticleRanks n) (h : particleStage hn stage s r = some out) :
    out.evidence = s.evidence*populationFactor (fun i => stage.potential (s.pop i)) ∧
    ∀ i, offspringStep (stageAncestors hn stage s.pop) stage.mutation s.pop i (r.ancestor i) (r.mutation i) = some (out.pop i) := by
  unfold particleStage at h
  cases hs : particleBatch (stageAncestors hn stage s.pop) stage.mutation s.pop r.ancestor r.mutation with
  | none => simp [hs] at h
  | some pop =>
    simp [hs] at h
    rw [← h]
    exact ⟨ rfl,particle_batch_refines _ _ _ _ _ _ hs ⟩

def runParticles {n d : Nat} (hn : 0 < n) : List (FiniteStage d × ParticleRanks n) ->
    ParticleState n d -> Option (ParticleState n d)
  | [], s => some s
  | (stage,r)::rest,s => (particleStage hn stage s r).bind (runParticles hn rest)

/-- The trace relation retains each stage's exact evidence update and
all selected offspring. It does not depend on a hidden global RNG. -/
inductive ParticleTrace {n d : Nat} (hn : 0 < n) :
    List (FiniteStage d × ParticleRanks n) -> ParticleState n d -> ParticleState n d -> Prop
  | nil (s : ParticleState n d) : ParticleTrace hn [] s s
  | cons (stage : FiniteStage d) (r : ParticleRanks n) (rest : List (FiniteStage d × ParticleRanks n))
      (s next out : ParticleState n d) :
      next.evidence = s.evidence*populationFactor (fun i => stage.potential (s.pop i)) ->
      (∀ i, offspringStep (stageAncestors hn stage s.pop) stage.mutation s.pop i (r.ancestor i) (r.mutation i) = some (next.pop i)) ->
      ParticleTrace hn rest next out -> ParticleTrace hn ((stage,r)::rest) s out

theorem particle_run_trace {n d : Nat} (hn : 0 < n) (stages : List (FiniteStage d × ParticleRanks n))
    (s out : ParticleState n d) (h : runParticles hn stages s = some out) : ParticleTrace hn stages s out := by
  induction stages generalizing s with
  | nil =>
    simp [runParticles] at h
    subst out
    exact .nil s
  | cons head rest ih =>
    rcases head with ⟨ stage,r ⟩
    rw [runParticles] at h
    cases hs : particleStage hn stage s r with
    | none => simp [hs] at h
    | some next =>
      have hn' : runParticles hn rest next = some out := by simpa [hs] using h
      obtain ⟨ he,ho ⟩ := particle_stage_refines hn stage s next r hs
      exact .cons stage r rest s next out he ho (ih next hn')

theorem initialized_project {n d : Nat} (hn : 0 < n) (w : Fin d -> ℝ) (hw : (∑ y,w y) = 1) :
    projectPopulation (independentMass (fun _ : Fin n => w)) = w := by
  funext y
  unfold projectPopulation
  rw [independent_empirical_mean _ (fun _ => hw)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn']

theorem independent_initial_evidence_unbiased {n d : Nat} (hn : 0 < n) (stages : List (FiniteStage d))
    (w : Fin d -> ℝ) (hw : (∑ y,w y) = 1) :
    (∑ pop,weightedRun hn stages (independentMass (fun _ : Fin n => w)) pop) = ∑ y,fkRun stages w y :=
  multistage_evidence_unbiased hn stages _ w (initialized_project hn w hw)

/-- The simultaneous batch is exactly the product of the slot results.
This converse to the refinement theorem is needed to count its actual
joint preimage, rather than only individual offspring marginals. -/
theorem particle_batch_output_iff {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) (r s : Fin n -> Nat) :
    particleBatch A Q pop r s = some out ↔
      ∀ i, offspringStep A Q pop i (r i) (s i) = some (out i) := by
  constructor
  · intro h; exact particle_batch_refines A Q pop out r s h
  · intro h
    unfold particleBatch
    dsimp only
    have hs : ∀ i, (offspringStep A Q pop i (r i) (s i)).isSome := by intro i; simp [h i]
    rw [dif_pos hs]
    congr 1
    funext i
    have he := (Option.some_get (hs i)).symm
    exact Option.some.inj (he.symm.trans (h i))

def rankPairSet {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d) : Finset (Nat × Nat) :=
  Finset.range A.total ×ˢ Finset.range Q.total

def slotPreimage {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) (i : Fin n) : Finset (Nat × Nat) :=
  (rankPairSet A Q).filter (fun rs => offspringStep A Q pop i rs.1 rs.2 = some (out i))

def jointPreimage {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) : Finset (Fin n -> Nat × Nat) :=
  (Fintype.piFinset (fun _ : Fin n => rankPairSet A Q)).filter
    (fun rs => particleBatch A Q pop (fun i => (rs i).1) (fun i => (rs i).2) = some out)

theorem joint_preimage_eq {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) : jointPreimage A Q pop out = Fintype.piFinset (slotPreimage A Q pop out) := by
  ext rs
  simp only [jointPreimage,slotPreimage,Finset.mem_filter,Fintype.mem_piFinset,particle_batch_output_iff]
  constructor
  · rintro ⟨ ha,hb ⟩ i; exact ⟨ ha i,hb i ⟩
  · intro h; exact ⟨ fun i => (h i).1,fun i => (h i).2 ⟩

theorem joint_preimage_count {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) :
    (jointPreimage A Q pop out).card = ∏ i,(slotPreimage A Q pop out i).card := by
  rw [joint_preimage_eq,Fintype.card_piFinset]

/-- The actual batch's uniform joint-rank event probability. The product
law follows from finite counting, with no numerical approximation. -/
noncomputable def jointRankMass {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) : ℝ :=
  ((jointPreimage A Q pop out).card : ℝ)/((A.total*Q.total : Nat) : ℝ)^n

theorem joint_rank_mass_eq {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d)
    (pop out : Fin n -> Fin d) : jointRankMass A Q pop out = independentMass (offspringMass A Q pop) out := by
  unfold jointRankMass independentMass
  rw [joint_preimage_count]
  push_cast
  unfold offspringMass slotPreimage rankPairSet
  rw [Finset.prod_div_distrib]
  simp

theorem actual_stage_mass_eq {n d : Nat} (hn : 0 < n) (stage : FiniteStage d) (pop out : Fin n -> Fin d) :
    jointRankMass (stageAncestors hn stage pop) stage.mutation pop out = stageMass hn stage pop out :=
  joint_rank_mass_eq _ _ _ _

/-- The finite source cardinality used by jointRankMass is exact. -/
theorem joint_source_card {n d : Nat} (A : IntegerProposal n) (Q : IntegerProposal d) :
    (Fintype.piFinset (fun _ : Fin n => rankPairSet A Q)).card = (A.total*Q.total)^n := by
  rw [Fintype.card_piFinset]
  simp [rankPairSet,Finset.card_product]

end AxiomInfer.SMC

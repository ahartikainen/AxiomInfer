import AxiomInfer.SMC.Multistage
import AxiomInfer.SMC.RealResampling
import AxiomInfer.Variational.NumericalAffine

set_option autoImplicit false
namespace AxiomInfer.SMC

open AxiomInfer.Numerics AxiomInfer.Probability
open scoped BigOperators

/-- Finite-state real-potential stage, allowing exact zeros. -/
structure RealStage (d : Nat) where
  potential : Fin d → ℝ
  nonnegative : ∀ x, 0 ≤ potential x
  mutation : Finite.Kernel (Fin d)

noncomputable def realFactor {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) : ℝ :=
  (∑ i,stage.potential (pop i))/(n : ℝ)

theorem real_factor_nonneg {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) :
    0 ≤ realFactor stage pop := div_nonneg (Finset.sum_nonneg fun i _ => stage.nonnegative (pop i)) (by positivity)

theorem real_factor_fk_total {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) :
    (∑ y,fkStep (empirical pop) stage.potential stage.mutation y) = realFactor stage pop := by
  rw [fk_step_total,empirical_weighted_sum]
  rfl

theorem empirical_nonneg {n d : Nat} (pop : Fin n → Fin d) (y : Fin d) : 0 ≤ empirical pop y := by
  unfold empirical
  exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (by positivity)

theorem extinct_fk_zero {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d)
    (h : realFactor stage pop = 0) (y : Fin d) : fkStep (empirical pop) stage.potential stage.mutation y = 0 := by
  have hn := fk_step_nonneg (empirical pop) stage.potential stage.mutation (empirical_nonneg pop) stage.nonnegative
  have hsum := real_factor_fk_total stage pop
  exact le_antisymm (by rw [← h, ← hsum]; exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ y)) (hn y)

/-- On extinction, choose the identity offspring law as a bookkeeping
convention. The evidence factor is zero, so this choice has no effect on
any unnormalized expectation. No division by zero is needed. -/
noncomputable def realOffspring {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d)
    (i : Fin n) (y : Fin d) : ℝ :=
  if realFactor stage pop = 0 then if pop i = y then 1 else 0
  else fkStep (empirical pop) stage.potential stage.mutation y / realFactor stage pop

theorem real_offspring_total {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (i : Fin n) :
    (∑ y,realOffspring stage pop i y) = 1 := by
  unfold realOffspring
  by_cases h : realFactor stage pop = 0
  · simp [h]
  · simp only [h,if_false,← Finset.sum_div,real_factor_fk_total,div_self h]

theorem real_offspring_nonneg {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (i : Fin n) (y : Fin d) :
    0 ≤ realOffspring stage pop i y := by
  unfold realOffspring
  split
  · split <;> norm_num
  · exact div_nonneg (fk_step_nonneg _ _ _ (empirical_nonneg pop) stage.nonnegative y) (real_factor_nonneg stage pop)

theorem real_offspring_unnormalized {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (i : Fin n) (y : Fin d) :
    realFactor stage pop * realOffspring stage pop i y = fkStep (empirical pop) stage.potential stage.mutation y := by
  unfold realOffspring
  by_cases h : realFactor stage pop = 0
  · rw [if_pos h,h,zero_mul,extinct_fk_zero stage pop h y]
  · rw [if_neg h]
    field_simp [h]

noncomputable def realStageMass {n d : Nat} (stage : RealStage d) (pop out : Fin n → Fin d) : ℝ :=
  independentMass (realOffspring stage pop) out

theorem real_stage_mass_total {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) :
    (∑ out,realStageMass stage pop out) = 1 := independent_mass_total _ (real_offspring_total stage pop)

theorem real_stage_project_identity {n d : Nat} (hn : 0 < n) (stage : RealStage d) (pop : Fin n → Fin d) (y : Fin d) :
    realFactor stage pop * (∑ out,realStageMass stage pop out * empirical out y) =
      fkStep (empirical pop) stage.potential stage.mutation y := by
  unfold realStageMass
  rw [independent_empirical_mean _ (real_offspring_total stage pop),← mul_div_assoc,Finset.mul_sum]
  simp_rw [real_offspring_unnormalized]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn']

noncomputable def realWeightedAdvance {n d : Nat} (stage : RealStage d)
    (mass : (Fin n → Fin d) → ℝ) (out : Fin n → Fin d) : ℝ :=
  ∑ pop,mass pop*realFactor stage pop*realStageMass stage pop out

theorem real_advance_projects {n d : Nat} (hn : 0 < n) (stage : RealStage d) (mass : (Fin n → Fin d) → ℝ) :
    projectPopulation (realWeightedAdvance stage mass) = fkStep (projectPopulation mass) stage.potential stage.mutation := by
  funext y
  unfold projectPopulation realWeightedAdvance
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ pop,mass pop*(realFactor stage pop*(∑ out,realStageMass stage pop out*empirical out y)) := by
      apply Finset.sum_congr rfl
      intro pop _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro out _
      ring
    _ = ∑ pop,mass pop*fkStep (empirical pop) stage.potential stage.mutation y := by simp_rw [real_stage_project_identity hn stage]
    _ = _ := by
      unfold fkStep
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro pop _
      ring

noncomputable def realWeightedRun {n d : Nat} : List (RealStage d) →
    ((Fin n → Fin d) → ℝ) → ((Fin n → Fin d) → ℝ)
  | [],mass => mass
  | stage::rest,mass => realWeightedRun rest (realWeightedAdvance stage mass)

noncomputable def realFKRun {d : Nat} : List (RealStage d) → (Fin d → ℝ) → (Fin d → ℝ)
  | [],w => w
  | stage::rest,w => realFKRun rest (fkStep w stage.potential stage.mutation)

theorem real_run_projects {n d : Nat} (hn : 0 < n) (stages : List (RealStage d)) (mass : (Fin n → Fin d) → ℝ) :
    projectPopulation (realWeightedRun stages mass) = realFKRun stages (projectPopulation mass) := by
  induction stages generalizing mass with
  | nil => rfl
  | cons stage rest ih => rw [realWeightedRun,ih,real_advance_projects hn,realFKRun]

theorem real_evidence_unbiased {n d : Nat} (hn : 0 < n) (stages : List (RealStage d))
    (initial : (Fin n → Fin d) → ℝ) (w : Fin d → ℝ) (h : projectPopulation initial = w) :
    (∑ pop,realWeightedRun stages initial pop) = ∑ y,realFKRun stages w y := by
  rw [← project_total hn,real_run_projects hn,h]

/-- A numerical zero check is distinct from a positive-total certificate
and an unresolved comparison. -/
inductive WeightStatus where
  | extinct | positive | unresolved
  deriving DecidableEq, Repr

def weightStatus (total : RatInterval) : WeightStatus :=
  if total.hi ≤ 0 then .extinct else if 0 < total.lo then .positive else .unresolved

theorem weight_status_extinct (a : RatInterval) (x : ℝ) (hx : Contains a.real x) (h0 : 0 ≤ x)
    (h : weightStatus a = .extinct) : x = 0 := by
  unfold weightStatus at h
  split at h
  · have hle : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ‹a.hi ≤ 0›
    exact le_antisymm (hx.2.trans hle) h0
  · split at h <;> contradiction

theorem weight_status_positive (a : RatInterval) (x : ℝ) (hx : Contains a.real x)
    (h : weightStatus a = .positive) : 0 < x := by
  unfold weightStatus at h
  split at h
  · contradiction
  · split at h
    · have hp : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast ‹0 < a.lo›
      exact lt_of_lt_of_le hp hx.1
    · contradiction

end AxiomInfer.SMC

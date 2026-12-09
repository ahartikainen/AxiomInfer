import AxiomInfer.SMC.Extinction
import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory
open scoped BigOperators ENNReal

/-- Collapsed finite-state offspring weights. Integrating out the ancestor
is equivalent to multinomial ancestor selection followed by independent
mutation. This dense correctness reference may recompute weights and
prefixes; no optimized complexity bound is claimed. -/
noncomputable def collapsedWeight {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (y : Fin d) : ℝ :=
  ∑ i,stage.potential (pop i)*stage.mutation.mass (pop i) y

theorem collapsed_weight_nonneg {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (y : Fin d) :
    0 ≤ collapsedWeight stage pop y := Finset.sum_nonneg fun i _ => mul_nonneg (stage.nonnegative _) (stage.mutation.nonneg _ _)

theorem collapsed_weight_total {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) :
    (∑ y,collapsedWeight stage pop y) = ∑ i,stage.potential (pop i) := by
  unfold collapsedWeight
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,stage.mutation.row_sum,mul_one]

theorem collapsed_weight_fk {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (y : Fin d) :
    fkStep (empirical pop) stage.potential stage.mutation y = collapsedWeight stage pop y/(n : ℝ) := by
  simpa only [fkStep,collapsedWeight,mul_assoc] using empirical_weighted_sum pop (fun x => stage.potential x*stage.mutation.mass x y)

theorem collapsed_offspring {n d : Nat} (stage : RealStage d) (pop : Fin n → Fin d) (hn : 0 < n)
    (hp : 0 < realFactor stage pop) (i : Fin n) (y : Fin d) :
    realOffspring stage pop i y = collapsedWeight stage pop y/(∑ j,collapsedWeight stage pop j) := by
  rw [realOffspring,if_neg hp.ne',collapsed_weight_fk,collapsed_weight_total]
  unfold realFactor
  have hnr : (n : ℝ) ≠ 0 := by positivity
  field_simp [hnr]

def extendReal {d : Nat} (w : Fin d → ℝ) (i : Nat) : ℝ := if h : i < d then w ⟨i,h⟩ else 0

def extendBox {d : Nat} (b : Fin d → RatInterval) (i : Nat) : RatInterval := if h : i < d then b ⟨i,h⟩ else RatInterval.point 0

theorem extend_real_total {d : Nat} (w : Fin d → ℝ) : realPrefix (extendReal w) d = ∑ i,w i := by
  unfold realPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [extendReal,i.isLt]

theorem extend_real_nonneg {d : Nat} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (j : Nat) : 0 ≤ extendReal w j := by
  unfold extendReal
  split
  · exact hw _
  · rfl

theorem extend_box_sound {d : Nat} (b : Fin d → RatInterval) (w : Fin d → ℝ)
    (h : ∀ i, Contains (b i).real (w i)) (j : Nat) : Contains (extendBox b j).real (extendReal w j) := by
  unfold extendBox extendReal
  split <;> rename_i hh
  · simp [hh,h]
  · simpa [hh] using rat_point_sound 0

def natToFin (d : Nat) (j : Nat) : Option (Fin d) := if h : j < d then some ⟨j,h⟩ else none

def boxFiniteSelect {d : Nat} (p : Nat) (b : Fin d → RatInterval) (u : RatInterval) : Option (Fin d) :=
  (boxRealSelect p (extendBox b) d u).bind (natToFin d)

noncomputable def idealFiniteSelect {d : Nat} (w : Fin d → ℝ) (u : ℝ) : Option (Fin d) :=
  (realSelect (extendReal w) d (u*realPrefix (extendReal w) d)).bind (natToFin d)

theorem box_finite_select_sound {d : Nat} (p : Nat) (b : Fin d → RatInterval) (w : Fin d → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (hw : ∀ i, 0 ≤ w i) (u : RatInterval) (r : ℝ)
    (hr : Contains u.real r) (y : Fin d) (h : boxFiniteSelect p b u = some y) : idealFiniteSelect w r = some y := by
  unfold boxFiniteSelect at h
  cases hs : boxRealSelect p (extendBox b) d u with
  | none => simp [hs] at h
  | some j =>
    have he := box_real_select_sound p (extendBox b) (extendReal w) (extend_box_sound b w hb) (extend_real_nonneg w hw) d u r hr j hs
    simpa [idealFiniteSelect,he,hs] using h

theorem ideal_finite_select_iff {d : Nat} (w : Fin d → ℝ) (u : ℝ) (j : Fin d) :
    idealFiniteSelect w u = some j ↔ realSelect (extendReal w) d (u*realPrefix (extendReal w) d) = some j.val := by
  unfold idealFiniteSelect
  cases h : realSelect (extendReal w) d (u*realPrefix (extendReal w) d) with
  | none => simp
  | some k =>
    have hk := (real_select_sound _ _ _ _ h).1
    simp only [Option.bind_some,natToFin,dif_pos hk,Option.some.injEq,Fin.ext_iff]

theorem finite_select_cell_mass {d : Nat} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i,w i) (y : Fin d) :
    (volume : Measure ℝ) {u | 0 ≤ u ∧ u < 1 ∧ idealFiniteSelect w u = some y} = ENNReal.ofReal (w y/(∑ i,w i)) := by
  simp_rw [ideal_finite_select_iff]
  rw [real_select_uniform_mass (extendReal w) (extend_real_nonneg w hw) d y.val (by simpa [extend_real_total] using ht) y.isLt,
    extend_real_total]
  simp [extendReal,y.isLt]

theorem finite_select_cell_measurable {d : Nat} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (y : Fin d) :
    MeasurableSet {u : ℝ | 0 ≤ u ∧ u < 1 ∧ idealFiniteSelect w u = some y} := by
  simp_rw [ideal_finite_select_iff,real_select_cell_iff _ (extend_real_nonneg w hw) _ _ _ y.isLt]
  exact (measurableSet_le measurable_const measurable_id).inter ((measurableSet_lt measurable_id measurable_const).inter
    ((measurableSet_le measurable_const (measurable_id.mul_const _)).inter (measurableSet_lt (measurable_id.mul_const _) measurable_const)))

/-- Source is product Lebesgue restricted to the unit cube. These cell
sets already include the restriction; the joint probability is exactly
its product-volume mass. -/
theorem collapsed_population_law {n d : Nat} (stage : RealStage d) (pop out : Fin n → Fin d)
    (hn : 0 < n) (hp : 0 < realFactor stage pop) :
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (Set.univ.pi (fun i => {u : ℝ | 0 ≤ u ∧ u < 1 ∧ idealFiniteSelect (collapsedWeight stage pop) u = some (out i)})) =
      ENNReal.ofReal (realStageMass stage pop out) := by
  have ht : 0 < ∑ y,collapsedWeight stage pop y := by
    rw [collapsed_weight_total]
    have hnr : 0 < (n : ℝ) := by positivity
    simpa using (lt_div_iff₀ hnr).mp (show 0 < (∑ i,stage.potential (pop i))/(n : ℝ) from hp)
  rw [Measure.pi_pi]
  simp_rw [finite_select_cell_mass _ (collapsed_weight_nonneg stage pop) ht]
  unfold realStageMass independentMass
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => real_offspring_nonneg stage pop i (out i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [collapsed_offspring stage pop hn hp]

structure RealBoxStage (d : Nat) where
  potential : Fin d → RatInterval
  mutation : Fin d → Fin d → RatInterval

def RealBoxStage.Sound {d : Nat} (b : RealBoxStage d) (stage : RealStage d) : Prop :=
  (∀ x, Contains (b.potential x).real (stage.potential x)) ∧
  (∀ x y, Contains (b.mutation x y).real (stage.mutation.mass x y))

def collapsedBox {n d : Nat} (p : Nat) (b : RealBoxStage d) (pop : Fin n → Fin d) (y : Fin d) : RatInterval :=
  vectorSum p n (fun i => (b.potential (pop i)).mul (b.mutation (pop i) y))

theorem collapsed_box_sound {n d : Nat} (p : Nat) (b : RealBoxStage d) (stage : RealStage d)
    (hb : b.Sound stage) (pop : Fin n → Fin d) (y : Fin d) :
    Contains (collapsedBox p b pop y).real (collapsedWeight stage pop y) :=
  vector_sum_sound p n _ _ (fun i => rat_mul_sound _ _ _ _ (hb.1 _) (hb.2 _ _))

structure RealBoxPopulation (n d : Nat) where
  pop : Fin n → Fin d
  evidence : RatInterval

structure RealPopulation (n d : Nat) where
  pop : Fin n → Fin d
  evidence : ℝ

def PopulationRefines {n d : Nat} (b : RealBoxPopulation n d) (s : RealPopulation n d) : Prop :=
  b.pop = s.pop ∧ Contains b.evidence.real s.evidence

noncomputable def idealRealStage {n d : Nat} (stage : RealStage d) (s : RealPopulation n d) (u : Fin n → ℝ) : Option (RealPopulation n d) := by
  classical
  exact if realFactor stage s.pop = 0 then some ⟨s.pop,0⟩ else
    (HMC.gatherOptions (fun i => idealFiniteSelect (collapsedWeight stage s.pop) (u i))).map
      (fun pop => ⟨pop,s.evidence*realFactor stage s.pop⟩)

def boxRealStage {n d : Nat} (p : Nat) (b : RealBoxStage d) (s : RealBoxPopulation n d) (u : Fin n → RatInterval) : Option (RealBoxPopulation n d) := do
  let factor ← AxiomInfer.Variational.boxMean p n (fun i => b.potential (s.pop i))
  match weightStatus factor with
  | .extinct => return ⟨s.pop,RatInterval.point 0⟩
  | .unresolved => none
  | .positive =>
    let pop ← HMC.gatherOptions (fun i => boxFiniteSelect p (collapsedBox p b s.pop) (u i))
    return ⟨pop,(s.evidence.mul factor).regrid p⟩

theorem box_real_stage_sound {n d : Nat} (p : Nat) (b : RealBoxStage d) (stage : RealStage d) (hb : b.Sound stage)
    (s out : RealBoxPopulation n d) (r : RealPopulation n d) (hs : PopulationRefines s r)
    (u : Fin n → RatInterval) (ur : Fin n → ℝ) (hu : ∀ i, Contains (u i).real (ur i))
    (ho : boxRealStage p b s u = some out) : ∃ ref, idealRealStage stage r ur = some ref ∧ PopulationRefines out ref := by
  unfold boxRealStage at ho
  cases hf : AxiomInfer.Variational.boxMean p n (fun i => b.potential (s.pop i)) with
  | none => simp [hf] at ho
  | some f =>
    have hfr : Contains f.real (realFactor stage r.pop) := by
      rw [← hs.1]
      exact AxiomInfer.Variational.box_mean_sound p n _ _ (fun i => hb.1 _) f hf
    simp only [hf,Option.bind_some] at ho
    cases hst : weightStatus f with
    | unresolved => simp [hst] at ho
    | extinct =>
      have hz := weight_status_extinct f _ hfr (real_factor_nonneg stage r.pop) hst
      simp [hst] at ho
      rw [← ho]
      exact ⟨⟨r.pop,0⟩,by simp [idealRealStage,hz],hs.1,rat_point_sound 0⟩
    | positive =>
      have hp := weight_status_positive f _ hfr hst
      cases hpop : HMC.gatherOptions (fun i => boxFiniteSelect p (collapsedBox p b s.pop) (u i)) with
      | none => simp [hst,hpop] at ho
      | some pop =>
        simp [hst,hpop] at ho
        rw [← ho]
        have hg := (HMC.gather_options_some _ pop).mp hpop
        have hr : HMC.gatherOptions (fun i => idealFiniteSelect (collapsedWeight stage r.pop) (ur i)) = some pop := by
          apply (HMC.gather_options_some _ pop).mpr
          intro i
          rw [← hs.1]
          exact box_finite_select_sound p _ _ (collapsed_box_sound p b stage hb s.pop) (collapsed_weight_nonneg stage s.pop) _ _ (hu i) _ (hg i)
        exact ⟨⟨pop,r.evidence*realFactor stage r.pop⟩,by simp [idealRealStage,hp.ne',hr],rfl,
          rat_regrid_sound p _ _ (rat_mul_sound _ _ _ _ hs.2 hfr)⟩

/-- A fixed sequence of real-weight stages. The complete population and
unnormalized evidence product are carried; a numerical failure does not
become extinction or trigger replacement random inputs. -/
def boxRealRun {n d : Nat} (p : Nat) : List (RealBoxStage d × (Fin n → RatInterval)) → RealBoxPopulation n d → Option (RealBoxPopulation n d)
  | [],s => some s
  | (b,u)::rest,s => (boxRealStage p b s u).bind (boxRealRun p rest)

noncomputable def idealRealRun {n d : Nat} : List (RealStage d × (Fin n → ℝ)) → RealPopulation n d → Option (RealPopulation n d)
  | [],s => some s
  | (stage,u)::rest,s => (idealRealStage stage s u).bind (idealRealRun rest)

def StageRefines {n d : Nat} (a : RealBoxStage d × (Fin n → RatInterval)) (r : RealStage d × (Fin n → ℝ)) : Prop :=
  a.1.Sound r.1 ∧ ∀ i, Contains (a.2 i).real (r.2 i)

theorem box_real_run_sound {n d : Nat} (p : Nat) (bs : List (RealBoxStage d × (Fin n → RatInterval)))
    (rs : List (RealStage d × (Fin n → ℝ))) (h : List.Forall₂ StageRefines bs rs)
    (s out : RealBoxPopulation n d) (r : RealPopulation n d) (hs : PopulationRefines s r) (ho : boxRealRun p bs s = some out) :
    ∃ ref, idealRealRun rs r = some ref ∧ PopulationRefines out ref := by
  induction h generalizing s r with
  | nil => simp [boxRealRun] at ho; subst out; exact ⟨r,rfl,hs⟩
  | @cons a b bs rs hh ht ih =>
    cases a with
    | mk stage u =>
      cases b with
      | mk ref v =>
        rw [boxRealRun] at ho
        cases hstep : boxRealStage p stage s u with
        | none => simp [hstep] at ho
        | some next =>
          obtain ⟨rn,hrn,hn⟩ := box_real_stage_sound p stage ref hh.1 s next r hs u v hh.2 hstep
          obtain ⟨result,hr,href⟩ := ih next rn hn (by simpa [hstep] using ho)
          exact ⟨result,by simp [idealRealRun,hrn,hr],href⟩

end AxiomInfer.SMC

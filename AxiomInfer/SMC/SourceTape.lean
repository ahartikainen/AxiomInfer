import AxiomInfer.SMC.ContinuousRun
import AxiomInfer.SMC.ContinuousNumericalRun
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Probability AxiomInfer.Numerics MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

/-- Resampling and mutation have disjoint lanes. In particular the
mutation uniform is not selected by, or reused as, the ancestor uniform. -/
noncomputable def resamplingUniform : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure resamplingUniform := by
  constructor
  simp [resamplingUniform, Real.volume_Ico]

theorem ideal_finite_select_total {n : Nat} (w : Fin n → ℝ) (ht : 0 < ∑ i,w i)
    (u : ℝ) (hu : u ∈ Ico 0 1) : ∃ j, idealFiniteSelect w u = some j := by
  have htotal : 0 < realPrefix (extendReal w) n := by rwa [extend_real_total]
  obtain ⟨j,hj⟩ := real_select_total (extendReal w) n (u*realPrefix (extendReal w) n)
    (mul_nonneg hu.1 htotal.le) (by simpa using mul_lt_mul_of_pos_right hu.2 htotal)
  exact ⟨⟨j,(real_select_sound _ _ _ _ hj).1⟩,(ideal_finite_select_iff _ _ _).mpr hj⟩

/-- Totalization outside the unit interval is irrelevant to its law.
For positive total weights every valid source selects a real cell. -/
noncomputable def tapeAncestor {n : Nat} (fallback : Fin n) (w : Fin n → ℝ) (u : ℝ) : Fin n :=
  if u ∈ Ico 0 1 then (idealFiniteSelect w u).getD fallback else fallback

theorem tape_ancestor_exact {n : Nat} (fallback : Fin n) (w : Fin n → ℝ) (ht : 0 < ∑ i,w i)
    (u : ℝ) (hu : u ∈ Ico 0 1) : idealFiniteSelect w u = some (tapeAncestor fallback w u) := by
  obtain ⟨j,hj⟩ := ideal_finite_select_total w ht u hu
  simp [tapeAncestor,hu,hj]

theorem tape_ancestor_cell {n : Nat} (fallback : Fin n) (w : Fin n → ℝ) (ht : 0 < ∑ i,w i) (j : Fin n) :
    tapeAncestor fallback w ⁻¹' {j} ∩ Ico 0 1 = {u | 0 ≤ u ∧ u < 1 ∧ idealFiniteSelect w u = some j} := by
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_setOf_eq, mem_Ico]
  constructor
  · rintro ⟨he,hlo,hhi⟩
    exact ⟨hlo,hhi,he ▸ tape_ancestor_exact fallback w ht u ⟨hlo,hhi⟩⟩
  · rintro ⟨hlo,hhi,he⟩
    exact ⟨by simp [tapeAncestor,show u ∈ Ico 0 1 from ⟨hlo,hhi⟩,he],hlo,hhi⟩

theorem tape_ancestor_measurable {n : Nat} (fallback : Fin n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : 0 < ∑ i,w i) : Measurable (tapeAncestor fallback w) := by
  apply measurable_to_countable'
  intro j
  have hcell := tape_ancestor_cell fallback w ht j
  have hm : MeasurableSet (tapeAncestor fallback w ⁻¹' {j} ∩ Ico 0 1) := by
    rw [hcell]
    exact finite_select_cell_measurable w hw j
  have he : tapeAncestor fallback w ⁻¹' {j} = (tapeAncestor fallback w ⁻¹' {j} ∩ Ico 0 1) ∪
      (if fallback = j then (Ico 0 1)ᶜ else ∅) := by
    ext u
    by_cases h : u ∈ Ico (0 : ℝ) 1 <;> by_cases hj : fallback = j <;> simp [tapeAncestor,h,hj]
  rw [he]
  exact hm.union (by split <;> simp [measurableSet_Ico.compl])

theorem tape_ancestor_mass {n : Nat} (fallback : Fin n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : 0 < ∑ i,w i) (j : Fin n) :
    (resamplingUniform.map (tapeAncestor fallback w)) {j} = ENNReal.ofReal (w j / (∑ i,w i)) := by
  rw [Measure.map_apply (tape_ancestor_measurable fallback w hw ht) (measurableSet_singleton _),
    resamplingUniform, Measure.restrict_apply ((tape_ancestor_measurable fallback w hw ht) (measurableSet_singleton _)),
    tape_ancestor_cell fallback w ht]
  exact finite_select_cell_mass w hw ht j

variable {X : Type*} [MeasurableSpace X] {n : Nat}

noncomputable def tapeWeights (s : ContinuousStage X) (x : Fin n → X) : Fin n → ℝ :=
  fun i => (s.potential (x i)).toReal

theorem tape_weights_positive (s : ContinuousStage X) (x : Fin n → X)
    (ht : (∑ i,s.potential (x i)) ≠ 0) : 0 < ∑ i,tapeWeights s x i := by
  change 0 < ∑ i,(s.potential (x i)).toReal
  rw [← ENNReal.toReal_sum (fun i _ => s.finitePotential (x i))]
  exact ENNReal.toReal_pos ht (ENNReal.sum_ne_top.mpr fun i _ => s.finitePotential (x i))

/-- The actual half-open inverse-CDF selector realizes the ancestor
law proved in ContinuousRun, for arbitrary finite real potentials. -/
theorem tape_ancestor_law (s : ContinuousStage X) (x : Fin n → X) (fallback : Fin n)
    (ht : (∑ i,s.potential (x i)) ≠ 0) :
    resamplingUniform.map (tapeAncestor fallback (tapeWeights s x)) = ancestorLaw s x := by
  have hp := tape_weights_positive s x ht
  apply Measure.ext_of_singleton
  intro j
  have hw (i : Fin n) : 0 ≤ tapeWeights s x i := ENNReal.toReal_nonneg
  rw [tape_ancestor_mass fallback (tapeWeights s x) hw hp j, ENNReal.ofReal_div_of_pos hp]
  simp only [tapeWeights,ancestorLaw]
  rw [← ENNReal.toReal_sum (fun i _ => s.finitePotential (x i)), ENNReal.ofReal_toReal (s.finitePotential (x j)),
    ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun i _ => s.finitePotential (x i))]
  simp [Pi.single_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- One lane of the exact tape driver: actual categorical selector and
an independent uniform consumed by the supplied mutation realization. -/
noncomputable def tapeOffspring (s : ContinuousStage X) (x : Fin n → X) (fallback : Fin n)
    (m : X → I → X) (r : ℝ × I) : X := m (x (tapeAncestor fallback (tapeWeights s x) r.1)) r.2

noncomputable def laneTapeLaw : Measure (ℝ × I) := resamplingUniform.prod volume

instance : IsProbabilityMeasure laneTapeLaw := by
  unfold laneTapeLaw
  infer_instance

theorem tape_offspring_measurable (s : ContinuousStage X) (x : Fin n → X) (fallback : Fin n)
    (ht : (∑ i,s.potential (x i)) ≠ 0) (m : X → I → X) (hm : Measurable (Function.uncurry m)) :
    Measurable (tapeOffspring s x fallback m) := by
  have hs := tape_ancestor_measurable fallback (tapeWeights s x) (fun _ => ENNReal.toReal_nonneg) (tape_weights_positive s x ht)
  exact hm.comp (((measurable_of_countable x).comp (hs.comp measurable_fst)).prodMk measurable_snd)

/-- Unlike a collapsed mixture draw, this matches the two distinct
uniform streams used by the executable same-tape resampling driver. -/
theorem tape_offspring_law (s : ContinuousStage X) (x : Fin n → X) (fallback : Fin n)
    (ht : (∑ i,s.potential (x i)) ≠ 0) (m : X → I → X) (hm : Measurable (Function.uncurry m))
    (hlaw : ∀ x, volume.map (m x) = s.mutation x) :
    laneTapeLaw.map (tapeOffspring s x fallback m) = stageOffspring s x := by
  have hs := tape_ancestor_measurable fallback (tapeWeights s x) (fun _ => ENNReal.toReal_nonneg) (tape_weights_positive s x ht)
  rw [← ancestor_bind_mutation s x ht]
  ext1 A hA
  rw [Measure.map_apply (tape_offspring_measurable s x fallback ht m hm) hA, laneTapeLaw,
    Measure.prod_apply ((tape_offspring_measurable s x fallback ht m hm) hA),
    ← tape_ancestor_law s x fallback ht,
    Measure.bind_apply hA (measurable_of_countable (fun i : Fin n => s.mutation (x i))).aemeasurable,
    lintegral_map (measurable_of_countable (fun i : Fin n => s.mutation (x i) A)) hs]
  apply lintegral_congr
  intro u
  rw [← hlaw (x (tapeAncestor fallback (tapeWeights s x) u)), Measure.map_apply hm.of_uncurry_left hA]
  rfl

/-- Every lane has its own independent ancestor and mutation source.
The resulting population is exactly the Round 32 Markov kernel. -/
theorem tape_population_law (s : ContinuousStage X) (x : Fin n → X) (fallback : Fin n)
    (ht : (∑ i,s.potential (x i)) ≠ 0) (m : X → I → X) (hm : Measurable (Function.uncurry m))
    (hlaw : ∀ x, volume.map (m x) = s.mutation x) :
    (Measure.pi (fun _ : Fin n => laneTapeLaw)).map (fun r i => tapeOffspring s x fallback m (r i)) = populationKernel s x := by
  letI := stage_offspring_probability s x
  exact (measurePreserving_pi (fun _ : Fin n => laneTapeLaw) (fun _ : Fin n => stageOffspring s x)
    (f := fun _ => tapeOffspring s x fallback m) (fun _ =>
      ⟨tape_offspring_measurable s x fallback ht m hm, tape_offspring_law s x fallback ht m hm hlaw⟩)).map_eq

/-- Exact execution uses the same ancestor and mutation tapes that
appear in the above probability law. Extinction is handled separately
by the numerical driver, and is not an arbitrary resampling fallback. -/
noncomputable def exactTapeInput (s : ContinuousStage X) (m : X → I → X)
    (r : Fin n → ℝ × I) : ContinuousExactInput X n :=
  ⟨fun x => (s.potential x).toReal, fun j => (r j).1, fun x j i => m (x i) (r j).2⟩

theorem exact_tape_update_positive (s : ContinuousStage X) (m : X → I → X) (x : Fin n → X) (e : ℝ)
    (r : Fin n → ℝ × I) (fallback : Fin n) (ht : (∑ i,s.potential (x i)) ≠ 0)
    (hr : ∀ j, (r j).1 ∈ Ico 0 1) :
    continuousExactUpdate (exactTapeInput s m r) (x,e) = some (some
      (fun j => tapeOffspring s x fallback m (r j), e*((∑ i,tapeWeights s x i)/(n : ℝ)))) := by
  have hp := tape_weights_positive s x ht
  have hn : 0 < n := Nat.zero_lt_of_lt fallback.isLt
  have hfactor : 0 < (∑ i,tapeWeights s x i)/(n : ℝ) := div_pos hp (by exact_mod_cast hn)
  have hg := (HMC.gather_options_some (fun j => idealFiniteSelect (tapeWeights s x) (r j).1)
    (fun j => tapeAncestor fallback (tapeWeights s x) (r j).1)).mpr (fun j => tape_ancestor_exact fallback _ hp _ (hr j))
  change (if (∑ i,tapeWeights s x i)/(n : ℝ) = 0 then some none else
    (HMC.gatherOptions (fun j => idealFiniteSelect (tapeWeights s x) (r j).1)).map
      (fun ancestors => some (fun j => m (x (ancestors j)) (r j).2,e*((∑ i,tapeWeights s x i)/(n : ℝ))))) = _
  rw [if_neg hfactor.ne',hg]
  rfl

end AxiomInfer.SMC

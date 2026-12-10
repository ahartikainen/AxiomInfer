import AxiomInfer.SMC.SourceTape
import AxiomInfer.SMC.StageResolution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set unitInterval Filter
open scoped ENNReal BigOperators Topology

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- The categorical selector is measurable jointly in the current population
and the new draw, including the zero-total and out-of-range branches. -/
theorem joint_tape_ancestor_measurable (s : ContinuousStage X) (fallback : Fin n) :
    Measurable (fun z : (Fin n → X) × ℝ => tapeAncestor fallback (tapeWeights s z.1) z.2) := by
  have hw (i : Nat) : Measurable (fun z : (Fin n → X) × ℝ => extendReal (tapeWeights s z.1) i) := by
    by_cases hi : i < n
    · simpa [extendReal,hi,tapeWeights,Function.comp_def] using (ENNReal.measurable_toReal.comp (s.measurablePotential.comp ((measurable_pi_apply (⟨i,hi⟩ : Fin n)).comp measurable_fst)))
    · simp [extendReal,hi]
  have hp (k : Nat) : Measurable (fun z : (Fin n → X) × ℝ => realPrefix (extendReal (tapeWeights s z.1)) k) :=
    Finset.measurable_sum _ fun i _ => hw i
  have hc (j : Fin n) : MeasurableSet {z : (Fin n → X) × ℝ | z.2 ∈ Ico 0 1 ∧ idealFiniteSelect (tapeWeights s z.1) z.2 = some j} := by
    have he : {z : (Fin n → X) × ℝ | z.2 ∈ Ico 0 1 ∧ idealFiniteSelect (tapeWeights s z.1) z.2 = some j} =
        (Prod.snd ⁻¹' Ico 0 1) ∩ {z | realPrefix (extendReal (tapeWeights s z.1)) j.val ≤ z.2 * realPrefix (extendReal (tapeWeights s z.1)) n} ∩
        {z | z.2 * realPrefix (extendReal (tapeWeights s z.1)) n < realPrefix (extendReal (tapeWeights s z.1)) (j.val+1)} := by
      ext z
      simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,ideal_finite_select_iff]
      have hn : ∀ i, 0 ≤ extendReal (tapeWeights s z.1) i := extend_real_nonneg _ (fun _ => ENNReal.toReal_nonneg)
      rw [real_select_cell_iff (extendReal (tapeWeights s z.1)) hn n j.val _ j.isLt]
      unfold RealCell
      tauto
    rw [he]
    exact ((measurable_snd measurableSet_Ico).inter (measurableSet_le (hp _) (measurable_snd.mul (hp _)))).inter
      (measurableSet_lt (measurable_snd.mul (hp _)) (hp _))
  apply measurable_to_countable'
  intro j
  have he : (fun z : (Fin n → X) × ℝ => tapeAncestor fallback (tapeWeights s z.1) z.2) ⁻¹' {j} =
      {z | z.2 ∈ Ico 0 1 ∧ idealFiniteSelect (tapeWeights s z.1) z.2 = some j} ∪
      (if fallback = j then (⋃ k : Fin n, {z | z.2 ∈ Ico 0 1 ∧ idealFiniteSelect (tapeWeights s z.1) z.2 = some k})ᶜ else ∅) := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_setOf_eq,mem_iUnion,mem_compl_iff]
    by_cases hj : fallback = j <;> by_cases hu : z.2 ∈ Ico (0 : ℝ) 1 <;>
      cases hs : idealFiniteSelect (tapeWeights s z.1) z.2 <;>
      simp only [mem_Ico] at hu <;> simp [tapeAncestor,hj,hu,hs,mem_Ico]
  rw [he]
  apply (hc j).union
  split
  · exact (MeasurableSet.iUnion hc).compl
  · exact MeasurableSet.empty

/-- A fixed-stage tape realization uses separate independent uniforms for
ancestor selection and mutation. The zero-mass fallback has its own sampler;
its population is irrelevant to the zero-evidence estimator. -/
structure TapeStage (X : Type*) [MeasurableSpace X] where
  stage : ContinuousStage X
  mutate : X → I → X
  measurableMutate : Measurable (Function.uncurry mutate)
  mutationLaw : ∀ x, volume.map (mutate x) = stage.mutation x
  zeroDraw : I → X
  measurableZero : Measurable zeroDraw
  zeroLaw : volume.map zeroDraw = stage.fallback

abbrev PopulationTape (n : Nat) := Fin n → ℝ × I
noncomputable def populationTapeLaw (n : Nat) : Measure (PopulationTape n) :=
  Measure.pi (fun _ : Fin n => laneTapeLaw)
instance (n : Nat) : IsProbabilityMeasure (populationTapeLaw n) := by
  unfold populationTapeLaw; infer_instance

noncomputable def tapeStagePopulation (t : TapeStage X) (fallback : Fin n)
    (x : Fin n → X) (r : PopulationTape n) : Fin n → X :=
  fun j => if (∑ i,t.stage.potential (x i)) = 0 then t.zeroDraw (r j).2
    else tapeOffspring t.stage x fallback t.mutate (r j)

theorem joint_tape_population_measurable (t : TapeStage X) (fallback : Fin n) :
    Measurable (fun z : (Fin n → X) × PopulationTape n => tapeStagePopulation t fallback z.1 z.2) := by
  apply measurable_pi_lambda
  intro j
  have ha : Measurable (fun z : (Fin n → X) × PopulationTape n => tapeAncestor fallback (tapeWeights t.stage z.1) (z.2 j).1) :=
    (joint_tape_ancestor_measurable t.stage fallback).comp (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
  have hx : Measurable (fun z : (Fin n → X) × PopulationTape n => z.1 (tapeAncestor fallback (tapeWeights t.stage z.1) (z.2 j).1)) := by
    intro A hA
    have he : (fun z : (Fin n → X) × PopulationTape n => z.1 (tapeAncestor fallback (tapeWeights t.stage z.1) (z.2 j).1)) ⁻¹' A =
        ⋃ k : Fin n, ((fun z : (Fin n → X) × PopulationTape n => tapeAncestor fallback (tapeWeights t.stage z.1) (z.2 j).1) ⁻¹' {k}) ∩ ((fun z : (Fin n → X) × PopulationTape n => z.1 k) ⁻¹' A) := by
      ext z
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
      constructor
      · intro h; exact ⟨_,rfl,h⟩
      · rintro ⟨k,hk,h⟩; simpa [hk] using h
    rw [he]
    exact MeasurableSet.iUnion (fun k => (ha (measurableSet_singleton k)).inter (((measurable_pi_apply k).comp measurable_fst) hA))
  exact ((t.measurableZero.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))).ite
    (measurableSet_eq_fun ((stage_sum_measurable t.stage).comp measurable_fst) measurable_const)
    (t.measurableMutate.comp (hx.prodMk (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))))

theorem tape_stage_population_law (t : TapeStage X) (fallback : Fin n) (x : Fin n → X) :
    (populationTapeLaw n).map (tapeStagePopulation t fallback x) = populationKernel t.stage x := by
  by_cases hz : (∑ i,t.stage.potential (x i)) = 0
  · have hstage : stageOffspring t.stage x = t.stage.fallback := by simp [stageOffspring,continuousOffspring,hz]
    letI := t.stage.probabilityFallback
    have hsingle : MeasurePreserving (fun r : ℝ × I => t.zeroDraw r.2) laneTapeLaw t.stage.fallback := by
      refine ⟨t.measurableZero.comp measurable_snd,?_⟩
      change laneTapeLaw.map (t.zeroDraw ∘ Prod.snd) = _
      rw [← Measure.map_map t.measurableZero measurable_snd,laneTapeLaw,Measure.map_snd_prod,measure_univ,one_smul,t.zeroLaw]
    change (populationTapeLaw n).map (tapeStagePopulation t fallback x) = Measure.pi (fun _ : Fin n => stageOffspring t.stage x)
    rw [hstage]
    have he : tapeStagePopulation t fallback x = (fun r j => t.zeroDraw (r j).2) := by
      funext r j
      simp [tapeStagePopulation,hz]
    rw [he]
    exact (measurePreserving_pi (fun _ : Fin n => laneTapeLaw) (fun _ : Fin n => t.stage.fallback) (f := fun _ r => t.zeroDraw r.2) (fun _ => hsingle)).map_eq
  · have he : tapeStagePopulation t fallback x = (fun r j => tapeOffspring t.stage x fallback t.mutate (r j)) := by
      funext r j
      simp [tapeStagePopulation,hz]
    rw [he]
    exact tape_population_law t.stage x fallback hz t.mutate t.measurableMutate t.mutationLaw

noncomputable def scaledTapeStep (t : TapeStage X) (fallback : Fin n) (x : ScaledPopulation X n)
    (r : PopulationTape n) : ScaledPopulation X n := (scaledUpdate t.stage x,tapeStagePopulation t fallback x.2 r)

theorem scaled_tape_step_measurable (t : TapeStage X) (fallback : Fin n) :
    Measurable (fun z : ScaledPopulation X n × PopulationTape n => scaledTapeStep t fallback z.1 z.2) :=
  ((scaled_update_measurable t.stage).comp measurable_fst).prodMk
    ((joint_tape_population_measurable t fallback).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem scaled_tape_step_law (t : TapeStage X) (fallback : Fin n) (x : ScaledPopulation X n) :
    (populationTapeLaw n).map (scaledTapeStep t fallback x) = scaledKernel t.stage x := by
  rw [scaled_kernel_apply,← tape_stage_population_law t fallback x.2]
  have hm : Measurable (tapeStagePopulation t fallback x.2) := (joint_tape_population_measurable t fallback).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map (show Measurable (fun y : Fin n → X => (scaledUpdate t.stage x,y)) from measurable_const.prodMk measurable_id) hm]
  rfl

/-- Fresh independent tapes are attached to the current random state via a
product measure. This identity is the joint, state-dependent stage law. -/
theorem scaled_tape_pushforward (t : TapeStage X) (fallback : Fin n) (law : Measure (ScaledPopulation X n)) [SFinite law] :
    (law.prod (populationTapeLaw n)).map (fun z => scaledTapeStep t fallback z.1 z.2) = law.bind (scaledKernel t.stage) := by
  have hm := scaled_tape_step_measurable t fallback
  ext A hA
  rw [Measure.map_apply hm hA,Measure.prod_apply (hm hA),Measure.bind_apply hA (scaledKernel t.stage).measurable.aemeasurable]
  apply lintegral_congr
  intro x
  rw [← scaled_tape_step_law t fallback x,Measure.map_apply hm.of_uncurry_left hA]
  rfl

/-- One new independent product tape per stage; no stage can reuse the
randomness of the preceding population. -/
noncomputable def tapeRun (fallback : Fin n) (stages : List (TapeStage X)) (law : Measure (ScaledPopulation X n)) : Measure (ScaledPopulation X n) :=
  match stages with
  | [] => law
  | t::ts => tapeRun fallback ts ((law.prod (populationTapeLaw n)).map (fun z => scaledTapeStep t fallback z.1 z.2))

theorem tape_run_law (fallback : Fin n) (stages : List (TapeStage X)) (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    tapeRun fallback stages law = continuousRun (stages.map TapeStage.stage) law := by
  induction stages generalizing law with
  | nil => rfl
  | cons t ts ih =>
    rw [tapeRun,scaled_tape_pushforward, List.map_cons,continuousRun]
    letI := scaled_kernel_markov (n := n) t.stage
    letI : IsProbabilityMeasure (law.bind (scaledKernel t.stage)) := inferInstance
    exact ih _

theorem tape_run_unbiased (fallback : Fin n) (stages : List (TapeStage X)) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, scaledTest f y ∂tapeRun fallback stages (initialPopulation (n := n) μ) = ∫⁻ x, fkBackward (stages.map TapeStage.stage) f x ∂μ := by
  haveI : IsProbabilityMeasure (initialPopulation (n := n) μ) := by unfold initialPopulation; infer_instance
  rw [tape_run_law]
  exact continuous_run_unbiased (Nat.zero_lt_of_lt fallback.isLt) _ μ f hf

end AxiomInfer.SMC

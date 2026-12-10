import AxiomInfer.SMC.ContinuousParticle
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Representation

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- Fixed stage, with a genuine measurable mutation kernel and finite
nonnegative potentials. No finite-support assumption on the state space. -/
structure ContinuousStage (X : Type*) [MeasurableSpace X] where
  potential : X → ℝ≥0∞
  measurablePotential : Measurable potential
  finitePotential : ∀ x, potential x ≠ ∞
  mutation : Kernel X X
  markovMutation : IsMarkovKernel mutation
  fallback : Measure X
  probabilityFallback : IsProbabilityMeasure fallback

noncomputable def stageFactor (s : ContinuousStage X) (x : Fin n → X) : ℝ≥0∞ :=
  (∑ i, s.potential (x i)) * (n : ℝ≥0∞)⁻¹

noncomputable def stageOffspring (s : ContinuousStage X) (x : Fin n → X) : Measure X :=
  continuousOffspring (fun i => s.potential (x i)) (fun i => s.mutation (x i)) s.fallback

theorem stage_sum_measurable (s : ContinuousStage X) :
    Measurable (fun x : Fin n → X => ∑ i, s.potential (x i)) :=
  Finset.measurable_sum _ fun i _ => s.measurablePotential.comp (measurable_pi_apply i)

theorem stage_factor_measurable (s : ContinuousStage X) : Measurable (stageFactor (n := n) s) :=
  (stage_sum_measurable s).mul_const _

theorem stage_offspring_probability (s : ContinuousStage X) (x : Fin n → X) :
    IsProbabilityMeasure (stageOffspring s x) := by
  letI := s.markovMutation
  letI := s.probabilityFallback
  exact continuous_offspring_probability _ _ _ (ENNReal.sum_ne_top.mpr fun i _ => s.finitePotential (x i))

theorem stage_offspring_measurable (s : ContinuousStage X) : Measurable (stageOffspring (n := n) s) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hw : Measurable (fun x : Fin n → X => ∑ i, s.potential (x i) * s.mutation (x i) A) :=
    Finset.measurable_sum _ fun i _ => (s.measurablePotential.comp (measurable_pi_apply i)).mul
      ((s.mutation.measurable_coe hA).comp (measurable_pi_apply i))
  have he : (fun x : Fin n → X => stageOffspring s x A) = fun x =>
      if (∑ i, s.potential (x i)) = 0 then s.fallback A
      else (∑ i, s.potential (x i))⁻¹ * (∑ i, s.potential (x i) * s.mutation (x i) A) := by
    funext x
    unfold stageOffspring continuousOffspring
    split
    · rfl
    · simp [weightedMutation, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [he]
  exact measurable_const.ite (measurableSet_eq_fun (stage_sum_measurable (n := n) s) measurable_const)
    ((stage_sum_measurable s).inv.mul hw)

/-- Finite independent products of a measurable probability-measure
family are measurable. Proved on the generating rectangles. -/
theorem measurable_population_product {Y : Type*} [MeasurableSpace Y] (m : Y → Measure X)
    (hm : Measurable m) [∀ y, IsProbabilityMeasure (m y)] :
    Measurable (fun y => Measure.pi (fun _ : Fin n => m y)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro A ⟨r, hr, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hr i (mem_univ i))).comp hm

/-- The actual independent offspring product, now a measurable Markov
kernel of the entire input population. -/
noncomputable def populationKernel (s : ContinuousStage X) : Kernel (Fin n → X) (Fin n → X) := by
  letI := stage_offspring_probability (n := n) s
  exact ⟨fun x => Measure.pi (fun _ : Fin n => stageOffspring s x),
    measurable_population_product _ (stage_offspring_measurable s)⟩

theorem population_kernel_markov (s : ContinuousStage X) : IsMarkovKernel (populationKernel (n := n) s) := by
  constructor
  intro x
  letI := stage_offspring_probability s x
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => stageOffspring s x))
  infer_instance

/-- The ideal Feynman-Kac backward operator. -/
noncomputable def fkTest (s : ContinuousStage X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  s.potential x * ∫⁻ y, f y ∂s.mutation x

theorem fk_test_measurable (s : ContinuousStage X) (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fkTest s f) := s.measurablePotential.mul ((Measure.measurable_lintegral hf).comp s.mutation.measurable)

theorem empirical_test_measurable (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (empiricalTest (n := n) f) := measurable_const.mul
      (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i))

theorem population_kernel_project (hn : 0 < n) (s : ContinuousStage X) (x : Fin n → X)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    stageFactor s x * (∫⁻ y, empiricalTest f y ∂populationKernel s x) = empiricalTest (fkTest s f) x := by
  letI := s.markovMutation
  letI := s.probabilityFallback
  exact continuous_stage_project hn _ _ _ (ENNReal.sum_ne_top.mpr fun i _ => s.finitePotential (x i)) f hf

/-- State of the actual particle estimator: running evidence times the
normalized empirical population. Extinction sets the running evidence
to zero; subsequent fallback draws cannot resurrect it. -/
abbrev ScaledPopulation (X : Type*) (n : Nat) := ℝ≥0∞ × (Fin n → X)

noncomputable def scaledTest (f : X → ℝ≥0∞) (x : ScaledPopulation X n) : ℝ≥0∞ :=
  x.1 * empiricalTest f x.2

theorem scaled_test_measurable (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (scaledTest (n := n) f) := measurable_fst.mul ((empirical_test_measurable f hf).comp measurable_snd)

noncomputable def scaledUpdate (s : ContinuousStage X) (x : ScaledPopulation X n) : ℝ≥0∞ :=
  x.1 * stageFactor s x.2

theorem scaled_update_measurable (s : ContinuousStage X) : Measurable (scaledUpdate (n := n) s) :=
  measurable_fst.mul ((stage_factor_measurable s).comp measurable_snd)

/-- Draw offspring from the population law and attach the deterministically
updated evidence. This is a joint probability kernel, not an expectation
identity assumed as a contract. -/
noncomputable def scaledKernel (s : ContinuousStage X) : Kernel (ScaledPopulation X n) (ScaledPopulation X n) := by
  letI := population_kernel_markov (n := n) s
  exact (Kernel.deterministic (scaledUpdate s) (scaled_update_measurable s)).prod
    ((populationKernel s).comap Prod.snd measurable_snd)

theorem scaled_kernel_markov (s : ContinuousStage X) : IsMarkovKernel (scaledKernel (n := n) s) := by
  letI := population_kernel_markov (n := n) s
  unfold scaledKernel
  infer_instance

theorem scaled_kernel_apply (s : ContinuousStage X) (x : ScaledPopulation X n) :
    scaledKernel s x = (populationKernel s x.2).map (fun y => (scaledUpdate s x,y)) := by
  letI := population_kernel_markov (n := n) s
  unfold scaledKernel
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod]

theorem scaled_kernel_project (hn : 0 < n) (s : ContinuousStage X) (x : ScaledPopulation X n)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, scaledTest f y ∂scaledKernel s x = scaledTest (fkTest s f) x := by
  rw [scaled_kernel_apply, lintegral_map (scaled_test_measurable f hf) (show Measurable (fun y : Fin n → X => (scaledUpdate s x,y)) from measurable_const.prodMk measurable_id)]
  change ∫⁻ y, (x.1 * stageFactor s x.2) * empiricalTest f y ∂populationKernel s x.2 = _
  rw [lintegral_const_mul _ (empirical_test_measurable f hf), mul_assoc, population_kernel_project hn s x.2 f hf]
  rfl

/-- Recursion on a fixed stage schedule using actual probability laws. -/
noncomputable def continuousRun (stages : List (ContinuousStage X)) (law : Measure (ScaledPopulation X n)) : Measure (ScaledPopulation X n) :=
  match stages with
  | [] => law
  | s::ss => continuousRun ss (law.bind (scaledKernel s))

noncomputable def fkBackward (stages : List (ContinuousStage X)) (f : X → ℝ≥0∞) : X → ℝ≥0∞ :=
  match stages with
  | [] => f
  | s::ss => fkTest s (fkBackward ss f)

theorem fk_backward_measurable (stages : List (ContinuousStage X)) (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fkBackward stages f) := by
  induction stages with
  | nil => exact hf
  | cons s ss ih => exact fk_test_measurable _ _ ih

/-- Exact multistage projection, for any initial population law. -/
theorem continuous_run_project (hn : 0 < n) (stages : List (ContinuousStage X))
    (law : Measure (ScaledPopulation X n)) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, scaledTest f y ∂continuousRun stages law = ∫⁻ x, scaledTest (fkBackward stages f) x ∂law := by
  induction stages generalizing law with
  | nil => rfl
  | cons s ss ih =>
    change (∫⁻ y, scaledTest f y ∂continuousRun ss (law.bind (scaledKernel s))) = _
    rw [ih, Measure.lintegral_bind (scaledKernel s).measurable.aemeasurable
      (scaled_test_measurable _ (fk_backward_measurable ss f hf)).aemeasurable]
    exact lintegral_congr (fun x => scaled_kernel_project hn s x _ (fk_backward_measurable ss f hf))

noncomputable def initialPopulation (μ : Measure X) : Measure (ScaledPopulation X n) :=
  (Measure.pi (fun _ : Fin n => μ)).map (fun x => (1,x))

theorem continuous_run_unbiased (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, scaledTest f y ∂continuousRun stages (initialPopulation (n := n) μ) = ∫⁻ x, fkBackward stages f x ∂μ := by
  rw [continuous_run_project hn stages _ f hf, initialPopulation,
    lintegral_map (scaled_test_measurable _ (fk_backward_measurable stages f hf)) (show Measurable (fun y : Fin n → X => ((1 : ℝ≥0∞),y)) from measurable_const.prodMk measurable_id)]
  simp only [scaledTest, one_mul]
  exact continuous_population_lintegral hn μ _ (fk_backward_measurable stages f hf)

/-- Iteration of actual Markov kernels preserves probability, including
on the extinction branch. -/
theorem continuous_run_probability (stages : List (ContinuousStage X))
    (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    IsProbabilityMeasure (continuousRun stages law) := by
  induction stages generalizing law with
  | nil => exact ‹IsProbabilityMeasure law›
  | cons s ss ih =>
    letI := scaled_kernel_markov (n := n) s
    haveI : IsProbabilityMeasure (law.bind (scaledKernel s)) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ (scaledKernel s).measurable.aemeasurable]
      simp
    exact ih _

theorem empirical_one (hn : 0 < n) (x : Fin n → X) : empiricalTest (fun _ => 1) x = 1 := by
  simp only [empiricalTest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

/-- In particular, the product of empirical mean weights is an unbiased
normalizing-constant estimator for any fixed finite stage schedule. -/
theorem continuous_evidence_unbiased (hn : 0 < n) (stages : List (ContinuousStage X))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫⁻ y : ScaledPopulation X n, y.1 ∂continuousRun stages (initialPopulation μ) =
      ∫⁻ x, fkBackward stages (fun _ => 1) x ∂μ := by
  have h := continuous_run_unbiased hn stages μ (fun _ => 1) measurable_const
  simpa only [scaledTest, empirical_one hn, mul_one] using h

theorem extinct_scale_absorbing (s : ContinuousStage X) (x : Fin n → X) :
    scaledUpdate s (0,x) = 0 := by simp [scaledUpdate]

/-- The categorical ancestor law before mutation. The zero-total case
is handled by the separately specified fallback, not this law. -/
noncomputable def ancestorLaw (s : ContinuousStage X) (x : Fin n → X) : Measure (Fin n) :=
  (∑ i, s.potential (x i))⁻¹ • ∑ i, s.potential (x i) • Measure.dirac i

theorem ancestor_law_probability (s : ContinuousStage X) (x : Fin n → X)
    (h : (∑ i, s.potential (x i)) ≠ 0) : IsProbabilityMeasure (ancestorLaw s x) := by
  constructor
  simp [ancestorLaw, ENNReal.inv_mul_cancel h (ENNReal.sum_ne_top.mpr fun i _ => s.finitePotential (x i))]

/-- Actual ancestor selection followed by Markov mutation is exactly the
normalized offspring mixture on the positive-total branch. -/
theorem ancestor_bind_mutation (s : ContinuousStage X) (x : Fin n → X)
    (h : (∑ i, s.potential (x i)) ≠ 0) :
    (ancestorLaw s x).bind (fun i => s.mutation (x i)) = stageOffspring s x := by
  have hm : Measurable (fun i : Fin n => s.mutation (x i)) := measurable_of_countable _
  ext A hA
  rw [Measure.bind_apply hA hm.aemeasurable]
  unfold ancestorLaw stageOffspring continuousOffspring
  rw [if_neg h, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (measurable_of_countable (fun i : Fin n => s.mutation (x i) A)), weightedMutation]
  simp

/-- Each standard-Borel mutation kernel has a jointly measurable
uniform-driven realization. This is existence of an exact source map,
not an executable inverse transform for arbitrary models. -/
theorem mutation_uniform_realization [Nonempty X] [StandardBorelSpace X] (s : ContinuousStage X) :
    ∃ f : X → I → X, Measurable (Function.uncurry f) ∧ ∀ x, volume.map (f x) = s.mutation x := by
  letI := s.markovMutation
  exact s.mutation.exists_measurable_map_eq_unitInterval

/-- The mixture has a uniform-driven realization, and a fresh independent
uniform in each lane realizes the exact product offspring law. The
measurability here is joint in input population and source tape. -/
theorem population_uniform_realization [Nonempty X] [StandardBorelSpace X] (s : ContinuousStage X) :
    ∃ f : (Fin n → X) → I → X, Measurable (Function.uncurry f) ∧
      Measurable (fun z : (Fin n → X) × (Fin n → I) => fun i => f z.1 (z.2 i)) ∧
      ∀ x : Fin n → X,
        (Measure.pi (fun _ : Fin n => (volume : Measure I))).map (fun r i => f x (r i)) = populationKernel s x := by
  let κ : Kernel (Fin n → X) X := ⟨stageOffspring s, stage_offspring_measurable s⟩
  letI : IsMarkovKernel κ := ⟨stage_offspring_probability s⟩
  obtain ⟨f,hf,hlaw⟩ := κ.exists_measurable_map_eq_unitInterval
  refine ⟨f,hf,?_,?_⟩
  · apply measurable_pi_iff.mpr
    intro i
    exact hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · intro x
    letI := stage_offspring_probability s x
    exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure I))
      (fun _ : Fin n => stageOffspring s x)
      (f := fun _ r => f x r) (fun _ => ⟨hf.of_uncurry_left,hlaw x⟩)).map_eq

end AxiomInfer.SMC

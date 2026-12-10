import AxiomInfer.SMC.AdaptiveProgress

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {n : Nat}

/-- Allocate all source lanes for a fixed horizon up front, including
those ignored by a skip or by an extinct estimator. -/
abbrev AdaptiveRawTape (n k : Nat) := Fin k → PopulationTape n
noncomputable def adaptiveRawLaw (n k : Nat) : Measure (AdaptiveRawTape n k) :=
  Measure.pi (fun _ : Fin k => populationTapeLaw n)
instance (n k : Nat) : IsProbabilityMeasure (adaptiveRawLaw n k) := by
  unfold adaptiveRawLaw
  infer_instance

def adaptiveRawDraws : (ts : List (AdaptiveTapeStage X n)) → AdaptiveRawTape n ts.length → List (AdaptiveDraw X n)
  | [],_ => []
  | t::ts,r => (t,r 0)::adaptiveRawDraws ts (fun j => r j.succ)

noncomputable def adaptiveRawReplay (fallback : Fin n) :
    (ts : List (AdaptiveTapeStage X n)) → ScaledPopulation X n → AdaptiveRawTape n ts.length → ScaledPopulation X n
  | [],y,_ => y
  | t::ts,y,r => adaptiveRawReplay fallback ts (adaptiveTapeStep t fallback y (r 0)) (fun j => r j.succ)

theorem adaptive_raw_replay_eq (fallback : Fin n) (ts : List (AdaptiveTapeStage X n))
    (y : ScaledPopulation X n) (r : AdaptiveRawTape n ts.length) :
    adaptiveRawReplay fallback ts y r = adaptiveTapeReplay fallback (adaptiveRawDraws ts r) y := by
  induction ts generalizing y with
  | nil => rfl
  | cons t ts ih => exact ih _ _

theorem adaptive_raw_draws_valid (ts : List (AdaptiveTapeStage X n)) (r : AdaptiveRawTape n ts.length)
    (hr : ∀ i j, (r i j).1 ∈ Ico 0 1) : ∀ d ∈ adaptiveRawDraws ts r, ∀ j, (d.2 j).1 ∈ Ico 0 1 := by
  induction ts with
  | nil => simp [adaptiveRawDraws]
  | cons t ts ih =>
    intro d hd
    simp only [adaptiveRawDraws,List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hr 0
    · exact ih (fun i => r i.succ) (fun i => hr i.succ) d hd

theorem adaptive_raw_valid_ae (n k : Nat) : ∀ᵐ r ∂adaptiveRawLaw n k, ∀ i j, (r i j).1 ∈ Ico (0 : ℝ) 1 := by
  exact ae_all_iff.2 (fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => populationTapeLaw n) (i := i)).eventually (population_tape_valid_ae n))

theorem adaptive_raw_replay_measurable (fallback : Fin n) (ts : List (AdaptiveTapeStage X n)) :
    Measurable (fun z : ScaledPopulation X n × AdaptiveRawTape n ts.length => adaptiveRawReplay fallback ts z.1 z.2) := by
  induction ts with
  | nil => exact measurable_fst
  | cons t ts ih =>
    have hm : Measurable (fun z : ScaledPopulation X n × AdaptiveRawTape n (t::ts).length =>
        (adaptiveTapeStep t fallback z.1 (z.2 0),fun j : Fin ts.length => z.2 j.succ)) :=
      ((adaptive_tape_measurable t fallback).comp (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (ts.length+1))).comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr (fun (j : Fin ts.length) => (measurable_pi_apply j.succ).comp measurable_snd))
    exact ih.comp hm

/-- The actual deterministic replay of a single independent product tape
has the same law as iterative fresh-source sampling. No tape is drawn
conditional on branch selection or numerical success. -/
theorem adaptive_raw_replay_law (fallback : Fin n) (ts : List (AdaptiveTapeStage X n))
    (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    (law.prod (adaptiveRawLaw n ts.length)).map (fun z => adaptiveRawReplay fallback ts z.1 z.2) = adaptiveTapeRun fallback ts law := by
  induction ts generalizing law with
  | nil =>
    change (law.prod (adaptiveRawLaw n 0)).map Prod.fst = law
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  | cons t ts ih =>
    let P := ScaledPopulation X n
    let T := PopulationTape n
    let R := AdaptiveRawTape n ts.length
    let e : AdaptiveRawTape n (ts.length+1) ≃ᵐ T × R := MeasurableEquiv.piFinSuccAbove (fun _ => T) 0
    have he : MeasurePreserving e (adaptiveRawLaw n (ts.length+1)) ((populationTapeLaw n).prod (adaptiveRawLaw n ts.length)) := by
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (ts.length+1) => populationTapeLaw n) 0
    let g : P × AdaptiveRawTape n (ts.length+1) → P × (T × R) := Prod.map id e
    have hg : Measurable g := measurable_fst.prodMk (he.measurable.comp measurable_snd)
    have hsplit : (law.prod (adaptiveRawLaw n (ts.length+1))).map g = law.prod ((populationTapeLaw n).prod (adaptiveRawLaw n ts.length)) := by
      change (law.prod (adaptiveRawLaw n (ts.length+1))).map (Prod.map id e) = _
      rw [← Measure.map_prod_map _ _ measurable_id he.measurable, Measure.map_id,he.map_eq]
    let a : P × (T × R) ≃ᵐ (P × T) × R := MeasurableEquiv.prodAssoc.symm
    have ha : MeasurePreserving a (law.prod ((populationTapeLaw n).prod (adaptiveRawLaw n ts.length))) ((law.prod (populationTapeLaw n)).prod (adaptiveRawLaw n ts.length)) :=
      (measurePreserving_prodAssoc law (populationTapeLaw n) (adaptiveRawLaw n ts.length)).symm
    let step : P × T → P := fun z => adaptiveTapeStep t fallback z.1 z.2
    have hstep : Measurable step := adaptive_tape_measurable t fallback
    let law' := (law.prod (populationTapeLaw n)).map step
    haveI : IsProbabilityMeasure law' := Measure.isProbabilityMeasure_map_iff hstep.aemeasurable |>.mpr inferInstance
    let f : (P × T) × R → P × R := Prod.map step id
    have hf : Measurable f := (hstep.comp measurable_fst).prodMk measurable_snd
    have hupdate : ((law.prod (populationTapeLaw n)).prod (adaptiveRawLaw n ts.length)).map f = law'.prod (adaptiveRawLaw n ts.length) := by
      change ((law.prod (populationTapeLaw n)).prod (adaptiveRawLaw n ts.length)).map (Prod.map step id) = _
      rw [← Measure.map_prod_map _ _ hstep measurable_id, Measure.map_id]
    let tail : P × R → P := fun z => adaptiveRawReplay fallback ts z.1 z.2
    have ht : Measurable tail := adaptive_raw_replay_measurable fallback ts
    have hcomp : (fun z : P × AdaptiveRawTape n (t::ts).length => adaptiveRawReplay fallback (t::ts) z.1 z.2) = tail ∘ f ∘ a ∘ g := by
      funext z
      rfl
    rw [hcomp, ← Measure.map_map ht (hf.comp (ha.measurable.comp hg)),
      ← Measure.map_map hf (ha.measurable.comp hg), ← Measure.map_map ha.measurable hg]
    change ((law.prod (adaptiveRawLaw n (ts.length+1))).map g |>.map a |>.map f |>.map tail) = adaptiveTapeRun fallback (t::ts) law
    rw [hsplit, ha.map_eq, hupdate]
    exact ih law'

/-- End-to-end law of the deterministic replay from the full product
source, equal to the selected mathematical Markov schedule. -/
theorem adaptive_raw_kernel_law (fallback : Fin n) (ts : List (AdaptiveTapeStage X n))
    (law : Measure (ScaledPopulation X n)) [IsProbabilityMeasure law] :
    (law.prod (adaptiveRawLaw n ts.length)).map (fun z => adaptiveTapeReplay fallback (adaptiveRawDraws ts z.2) z.1) =
      adaptiveRun (ts.map AdaptiveTapeStage.spec) law := by
  simp_rw [← adaptive_raw_replay_eq]
  rw [adaptive_raw_replay_law,adaptive_tape_run_law]

end AxiomInfer.SMC

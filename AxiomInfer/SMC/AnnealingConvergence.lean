import AxiomInfer.SMC.AnnealingTarget

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

variable {X : Type*} [MeasurableSpace X] {n : Nat}

theorem anneal_schedule_length {prior : Measure X} (a : AnnealingFamily X prior) (k : Nat) (ds : List Nat) :
    (annealSchedule a k ds).length = ds.length := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => simp [annealSchedule,ih]

theorem positive_jumps_length_le_sum (ds : List Nat) (h : ∀ d ∈ ds, 0 < d) : ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hp := h d (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem anneal_partition_length_le (K d : Nat) (hd : 0 < d) : (annealPartition K d).length ≤ K := by
  exact (positive_jumps_length_le_sum _ (fun j hj => (anneal_partition_positive K d hd j hj).1)).trans_eq (anneal_partition_sum K d)

/-- A common potential bound for all partitions of the fixed finite grid.
The bound is deliberately conservative; it does not depend on the pilot. -/
theorem anneal_schedule_bound {prior : Measure X} (a : AnnealingFamily X prior) (k K : Nat)
    (ds : List Nat) (hds : ds.sum ≤ K) (M : ℝ≥0∞) (hM : 1 ≤ M) (hb : ∀ x, a.base x ≤ M) :
    ∀ s ∈ annealSchedule a k ds, ∀ x, s.potential x ≤ M^K := by
  induction ds generalizing k with
  | nil => simp [annealSchedule]
  | cons d ds ih =>
    simp only [List.sum_cons] at hds
    intro s hs x
    simp only [annealSchedule,List.mem_cons] at hs
    rcases hs with rfl | hs
    · change a.base x ^ d ≤ M ^ K
      exact (pow_le_pow_left' (hb x) d).trans (pow_le_pow_right' hM (by omega))
    · exact ih (k+d) (by omega) s hs x

theorem anneal_variance_bound_mono (T K n : Nat) (M B : ℝ≥0∞) (h : T ≤ K) (hM : 1 ≤ M.toReal) :
    runVarianceBound T n M B ≤ runVarianceBound K n M B := by
  unfold runVarianceBound
  have hp := pow_le_pow_right₀ hM h
  have ht : (T : ℝ) ≤ K := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_right hp (show 0 <= B.toReal from ENNReal.toReal_nonneg)
  have hs := pow_le_pow_left₀ (show 0 ≤ M.toReal^T*B.toReal by positivity) hm 2
  exact div_le_div_of_nonneg_right (mul_le_mul (show (T : ℝ)+1 ≤ (K : ℝ)+1 by linarith only [ht]) hs (sq_nonneg _) (by positivity)) (by positivity)

/-- The selected production schedule has a common error bound, even if
its pilot distribution varies with the production particle count. -/
theorem pilot_anneal_chebyshev {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (hn : 0 < n) (K : Nat)
    (pilot : Measure Nat) [IsProbabilityMeasure pilot] (hp : ∀ᵐ d ∂pilot, 0 < d)
    (f : X → ℝ≥0∞) (hf : Measurable f) (M B : ℝ≥0∞) (hM : 1 ≤ M) (hMfin : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, a.base x ≤ M) (hfb : ∀ x, f x ≤ B) (δ : ℝ) (hδ : 0 < δ) :
    pilotAnnealLaw a K pilot {y : ScaledPopulation X n | δ ≤ |(scaledTest f y).toReal - (∫⁻ x, f x ∂temperedMeasure a K).toReal|} ≤
      ENNReal.ofReal (runVarianceBound K n (M^K) B / δ^2) := by
  let target := (∫⁻ x, f x ∂temperedMeasure a K).toReal
  let A := {y : ScaledPopulation X n | δ ≤ |(scaledTest f y).toReal-target|}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((ENNReal.measurable_toReal.comp (scaled_test_measurable (n := n) f hf)).sub_const target))
  change pilotAnnealLaw a K pilot A ≤ _
  rw [pilotAnnealLaw,Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
  have hCfin : M^K ≠ ∞ := ENNReal.pow_ne_top hMfin
  have hC : 1 ≤ (M^K).toReal := by
    have he := (ENNReal.toReal_le_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞) hCfin).mpr (one_le_pow₀ hM)
    simpa using he
  calc
    _ ≤ ∫⁻ _ : Nat, ENNReal.ofReal (runVarianceBound K n (M^K) B / δ^2) ∂pilot := by
      apply lintegral_mono_ae
      filter_upwards [hp] with d hd
      let ds := annealPartition K d
      let ss := annealSchedule a 0 ds
      have hs : ss.length ≤ K := (anneal_schedule_length a 0 ds).trans_le (anneal_partition_length_le K d hd)
      have ht : (∫⁻ x, fkBackward ss f x ∂prior) = ∫⁻ x, f x ∂temperedMeasure a K := by
        simpa only [tempered_zero,Nat.zero_add,ds,ss,anneal_partition_sum] using anneal_schedule_target a 0 ds f hf
      have hpot := anneal_schedule_bound a 0 K ds (by simp [ds,anneal_partition_sum]) M hM hb
      have hc := continuous_run_chebyshev hn ss prior f hf (M^K) B hCfin hB hfb hpot δ hδ
      rw [ht] at hc
      exact hc.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (anneal_variance_bound_mono _ _ n _ _ hs hC) (sq_nonneg δ)))
    _ = _ := by simp

theorem pilot_anneal_evidence_chebyshev {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (hn : 0 < n) (K : Nat)
    (pilot : Measure Nat) [IsProbabilityMeasure pilot] (hp : ∀ᵐ d ∂pilot, 0 < d)
    (M : ℝ≥0∞) (hM : 1 ≤ M) (hMfin : M ≠ ∞) (hb : ∀ x, a.base x ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    pilotAnnealLaw a K pilot {y : ScaledPopulation X n | δ ≤ |y.1.toReal - (temperedMeasure a K univ).toReal|} ≤
      ENNReal.ofReal (runVarianceBound K n (M^K) 1 / δ^2) := by
  simpa only [scaledTest,empirical_one hn,mul_one,lintegral_one] using
    pilot_anneal_chebyshev a hn K pilot hp (fun _ => 1) measurable_const M 1 hM hMfin (by simp) hb (fun _ => le_rfl) δ hδ

/-- Uniform normalized concentration for all independent pilot laws.
Extinction is an error event; no finite-sample ratio unbiasedness is claimed. -/
theorem pilot_anneal_normalized_chebyshev {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (hn : 0 < n) (K : Nat)
    (pilot : Measure Nat) [IsProbabilityMeasure pilot] (hp : ∀ᵐ d ∂pilot, 0 < d)
    (f : X → ℝ≥0∞) (hf : Measurable f) (M B : ℝ≥0∞) (hM : 1 ≤ M) (hMfin : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, a.base x ≤ M) (hfb : ∀ x, f x ≤ B) (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (temperedMeasure a K univ).toReal) :
    let t := ratioTolerance (∫⁻ x, f x ∂temperedMeasure a K).toReal (temperedMeasure a K univ).toReal δ
    pilotAnnealLaw a K pilot {y : ScaledPopulation X n | y.1.toReal = 0 ∨
      δ ≤ |(empiricalTest f y.2).toReal - (∫⁻ x, f x ∂temperedMeasure a K).toReal/(temperedMeasure a K univ).toReal|} ≤
      ENNReal.ofReal (runVarianceBound K n (M^K) B / t^2) + ENNReal.ofReal (runVarianceBound K n (M^K) 1 / t^2) := by
  dsimp only
  let target := (∫⁻ x, f x ∂temperedMeasure a K).toReal
  let z := (temperedMeasure a K univ).toReal
  let t := ratioTolerance target z δ
  let law := pilotAnnealLaw (n := n) a K pilot
  have ht := ratio_tolerance_positive target z δ hz hδ
  calc
    _ ≤ law ({y | t ≤ |(scaledTest f y).toReal-target|} ∪ {y | t ≤ |y.1.toReal-z|}) :=
      measure_mono (normalized_bad_subset f target z δ hz hδ)
    _ ≤ law {y | t ≤ |(scaledTest f y).toReal-target|} + law {y | t ≤ |y.1.toReal-z|} := measure_union_le _ _
    _ ≤ _ := add_le_add (pilot_anneal_chebyshev a hn K pilot hp f hf M B hM hMfin hB hb hfb t ht)
      (pilot_anneal_evidence_chebyshev a hn K pilot hp M hM hMfin hb t ht)

theorem pilot_anneal_normalized_convergence {prior : Measure X} [IsProbabilityMeasure prior]
    (a : AnnealingFamily X prior) (K : Nat) (pilot : Nat → Measure Nat)
    [∀ j, IsProbabilityMeasure (pilot j)] (hp : ∀ j, ∀ᵐ d ∂pilot j, 0 < d)
    (f : X → ℝ≥0∞) (hf : Measurable f) (M B : ℝ≥0∞) (hM : 1 ≤ M) (hMfin : M ≠ ∞) (hB : B ≠ ∞)
    (hb : ∀ x, a.base x ≤ M) (hfb : ∀ x, f x ≤ B) (δ : ℝ) (hδ : 0 < δ)
    (hz : 0 < (temperedMeasure a K univ).toReal) :
    Tendsto (fun n : Nat => pilotAnnealLaw (n := n) a K (pilot n) {y | y.1.toReal = 0 ∨
      δ ≤ |(empiricalTest f y.2).toReal - (∫⁻ x, f x ∂temperedMeasure a K).toReal/(temperedMeasure a K univ).toReal|}) atTop (𝓝 0) := by
  let t := ratioTolerance (∫⁻ x, f x ∂temperedMeasure a K).toReal (temperedMeasure a K univ).toReal δ
  have hlim := (variance_bound_tendsto_zero K (M^K) B t).add (variance_bound_tendsto_zero K (M^K) 1 t)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : Nat)] with j hj
  exact pilot_anneal_normalized_chebyshev a hj K (pilot j) (hp j) f hf M B hM hMfin hB hb hfb δ hδ hz

end AxiomInfer.SMC

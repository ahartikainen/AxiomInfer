import AxiomInferPositionProvider.Search
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Continuity

set_option autoImplicit false
namespace AxiomInfer.Provider
open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Failure to resolve within the first `n` precisions. This is a
numerical event, not an ordinary Metropolis rejection or tape exhaustion. -/
def precisionFailureSet {S A : Type*} (attempt : S → Nat → Option A) (n : Nat) : Set S :=
  {s | positionPrecisionSearch (attempt s) (List.range n) = none}

theorem precision_failure_iff {S A : Type*} (attempt : S → Nat → Option A) (n : Nat) (s : S) :
    s ∈ precisionFailureSet attempt n ↔ ∀ p < n, attempt s p = none := by
  simp only [precisionFailureSet, Set.mem_ofPred_eq, position_precision_search_none, List.mem_range]

theorem precision_failure_antitone {S A : Type*} (attempt : S → Nat → Option A) :
    Antitone (precisionFailureSet attempt) := by
  intro n m hnm s hs
  rw [precision_failure_iff] at hs ⊢
  exact fun p hp => hs p (hp.trans_le hnm)

theorem precision_failure_measurable {S A : Type*} [MeasurableSpace S]
    (attempt : S → Nat → Option A)
    (hm : ∀ p, MeasurableSet {s | attempt s p = none}) (n : Nat) :
    MeasurableSet (precisionFailureSet attempt n) := by
  have he : precisionFailureSet attempt n = ⋂ i : Fin n, {s | attempt s i = none} := by
    ext s
    rw [precision_failure_iff]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i => h i i.isLt, fun h p hp => h ⟨p,hp⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun i => hm i

theorem precision_failure_intersection {S A : Type*} (attempt : S → Nat → Option A) :
    (⋂ n, precisionFailureSet attempt n) = {s | ∀ p, attempt s p = none} := by
  ext s
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, precision_failure_iff]
  exact ⟨fun h p => h (p+1) p (Nat.lt_succ_self p), fun h _ p _ => h p⟩

/-- Measurability of each finite failure event suffices for lifting
conditional almost-sure completion to the independent product source.
No Fubini interchange is asserted for arbitrary nonmeasurable searches. -/
theorem joint_precision_finite_ae {S T A : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure T) [SFinite ν]
    (attempt : S × T → Nat → Option A)
    (hm : ∀ p, MeasurableSet {s | attempt s p = none})
    (h : ∀ᵐ s ∂μ, ∀ᵐ t ∂ν, ∃ p a, attempt (s,t) p = some a) :
    ∀ᵐ z ∂μ.prod ν, ∃ k p a, positionPrecisionSearch (attempt z) (List.range (k+1)) = some (p,a) := by
  have he : {z | ∃ p a, attempt z p = some a} = (⋂ n, {z | attempt z n = none})ᶜ := by
    classical
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, not_forall]
    constructor
    · rintro ⟨p,a,ha⟩
      exact ⟨p,by simp [ha]⟩
    · rintro ⟨p,hp⟩
      cases hs : attempt z p with
      | none => exact (hp hs).elim
      | some a => exact ⟨p,a,hs⟩
  have hme : MeasurableSet {z | ∃ p a, attempt z p = some a} := by
    rw [he]
    exact (MeasurableSet.iInter hm).compl
  exact position_precision_search_ae (μ.prod ν) attempt ((Measure.ae_prod_iff_ae_ae hme).mpr h)

/-- A finite budget has a decreasing unresolved mass. If the attempts
resolve almost surely, this mass tends to zero; there is no assertion
of a uniform deterministic budget or a rate of convergence. -/
theorem precision_failure_mass_tendsto_zero {S A : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (attempt : S → Nat → Option A)
    (hm : ∀ p, MeasurableSet {s | attempt s p = none})
    (h : ∀ᵐ s ∂μ, ∃ p a, attempt s p = some a) :
    Tendsto (fun n => μ (precisionFailureSet attempt n)) atTop (𝓝 0) := by
  have hz : μ (⋂ n, precisionFailureSet attempt n) = 0 := by
    rw [precision_failure_intersection]
    have he : ∀ᵐ s ∂μ, ¬ ∀ p, attempt s p = none := by
      filter_upwards [h] with s hs
      obtain ⟨p,a,ha⟩ := hs
      intro hn
      have hh := hn p
      rw [ha] at hh
      contradiction
    simpa only [ae_iff, not_not] using he
  change Tendsto ((μ : Set S → ℝ≥0∞) ∘ precisionFailureSet attempt) atTop (𝓝 0)
  rw [← hz]
  exact tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (precision_failure_measurable attempt hm n).nullMeasurableSet)
    (precision_failure_antitone attempt) ⟨0,measure_ne_top μ _⟩

end AxiomInfer.Provider

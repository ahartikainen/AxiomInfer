import AxiomInfer.Probability.GaussianRejection
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AxiomInfer.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

abbrev TrialPair := ℝ × ℝ

/-- Independent Laplace proposal and acceptance uniform. The upstream
fair-sign / inverse-log mapping is the one in GaussianRejection. -/
noncomputable def trialLaw : Measure TrialPair := laplaceLaw.prod openUniform

instance trialLawProbability : IsProbabilityMeasure trialLaw := by
  letI := laplace_law_probability
  letI := open_uniform_probability
  unfold trialLaw
  infer_instance

noncomputable def acceptedIn (s : Set ℝ) : Set TrialPair :=
  {z | z.1 ∈ s ∧ z.2 ≤ gaussianAccept z.1}

noncomputable def rejected : Set TrialPair := {z | gaussianAccept z.1 < z.2}

theorem accepted_in_measurable (s : Set ℝ) (hs : MeasurableSet s) : MeasurableSet (acceptedIn s) := by
  have hm : Measurable gaussianAccept := by unfold gaussianAccept; fun_prop
  exact (hs.preimage measurable_fst).inter (measurableSet_le measurable_snd (hm.comp measurable_fst))

theorem rejected_measurable : MeasurableSet rejected := by
  have hm : Measurable gaussianAccept := by unfold gaussianAccept; fun_prop
  exact measurableSet_lt (hm.comp measurable_fst) measurable_snd

theorem rejected_eq_compl : rejected = (acceptedIn univ)ᶜ := by
  ext z
  simp [rejected, acceptedIn, not_le]

theorem accepted_rejected_disjoint (s : Set ℝ) : Disjoint (acceptedIn s) rejected := by
  rw [Set.disjoint_left]
  intro z hz hr
  exact (not_lt_of_ge hz.2) hr

theorem trial_accepted_mass (s : Set ℝ) (hs : MeasurableSet s) :
    trialLaw (acceptedIn s) = gaussianSuccessMass * gaussianReal 0 1 s :=
  gaussian_accepted_event s hs

theorem trial_rejected_mass : trialLaw rejected = 1 - gaussianSuccessMass := by
  rw [rejected_eq_compl, measure_compl (accepted_in_measurable univ MeasurableSet.univ) (measure_ne_top _ _),
    measure_univ, trial_accepted_mass univ MeasurableSet.univ, measure_univ, mul_one]

/-- First accepted proposal, with an explicit bounded exhaustion result. -/
noncomputable def firstGaussian : (n : Nat) → (Fin n → TrialPair) → Option ℝ
  | 0, _ => none
  | n+1, x => if (x 0).2 ≤ gaussianAccept (x 0).1 then some (x 0).1
    else firstGaussian n (fun i => x i.succ)

noncomputable def retryEvent (n : Nat) (s : Set ℝ) : Set (Fin n → TrialPair) :=
  {x | ∃ y ∈ s, firstGaussian n x = some y}

/-- Product source split into its first trial and the remaining trials. -/
noncomputable def trialSplit (n : Nat) : (Fin (n+1) → TrialPair) ≃ᵐ (TrialPair × (Fin n → TrialPair)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => TrialPair) 0

theorem trial_split_apply (n : Nat) (x : Fin (n+1) → TrialPair) :
    trialSplit n x = (x 0,fun i => x i.succ) := by
  rfl

theorem retry_event_succ (n : Nat) (s : Set ℝ) :
    retryEvent (n+1) s = trialSplit n ⁻¹' ((acceptedIn s ×ˢ univ) ∪ (rejected ×ˢ retryEvent n s)) := by
  ext x
  rw [Set.mem_preimage, trial_split_apply]
  by_cases h : (x 0).2 ≤ gaussianAccept (x 0).1
  · simp [retryEvent,firstGaussian,h,acceptedIn,rejected,not_lt_of_ge h]
  · simp [retryEvent,firstGaussian,h,acceptedIn,rejected,lt_of_not_ge h]

theorem retry_event_measurable (n : Nat) (s : Set ℝ) (hs : MeasurableSet s) :
    MeasurableSet (retryEvent n s) := by
  induction n with
  | zero => simp [retryEvent,firstGaussian]
  | succ n ih =>
    rw [retry_event_succ]
    exact (((accepted_in_measurable s hs).prod MeasurableSet.univ).union
      (rejected_measurable.prod ih)).preimage (trialSplit n).measurable

noncomputable def retrySuccess : Nat → ℝ≥0∞
  | 0 => 0
  | n+1 => gaussianSuccessMass + (1-gaussianSuccessMass)*retrySuccess n

theorem retry_success_le_one (n : Nat) : retrySuccess n ≤ 1 := by
  induction n with
  | zero => simp [retrySuccess]
  | succ n ih =>
    rw [retrySuccess]
    calc
      _ ≤ gaussianSuccessMass + (1-gaussianSuccessMass)*1 := by gcongr
      _ = 1 := by rw [mul_one, add_comm, tsub_add_cancel_of_le gaussian_success_le_one]

/-- Exact first-success law under the finite independent product source.
The normalized law on genuine success is Gaussian, not a law conditional
on a numerical enclosure having happened to resolve. -/
theorem retry_event_mass (n : Nat) (s : Set ℝ) (hs : MeasurableSet s) :
    (Measure.pi (fun _ : Fin n => trialLaw)) (retryEvent n s) = retrySuccess n * gaussianReal 0 1 s := by
  induction n with
  | zero => simp [retryEvent,firstGaussian,retrySuccess]
  | succ n ih =>
    rw [retry_event_succ]
    have hp : MeasurePreserving (trialSplit n) (Measure.pi (fun _ : Fin (n+1) => trialLaw))
        (trialLaw.prod (Measure.pi (fun _ : Fin n => trialLaw))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => trialLaw) 0
    have hA := (accepted_in_measurable s hs).prod (MeasurableSet.univ : MeasurableSet (univ : Set (Fin n → TrialPair)))
    have hB := rejected_measurable.prod (retry_event_measurable n s hs)
    have hd : Disjoint (acceptedIn s ×ˢ (univ : Set (Fin n → TrialPair))) (rejected ×ˢ retryEvent n s) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      exact Set.disjoint_left.mp (accepted_rejected_disjoint s) hz.1 hz'.1
    rw [← Measure.map_apply hp.measurable (hA.union hB),hp.map_eq,measure_union hd hB,
      Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,trial_accepted_mass s hs,trial_rejected_mass,ih,retrySuccess,add_mul,mul_assoc]

theorem retry_success_positive (n : Nat) : 0 < retrySuccess (n+1) := by
  rw [retrySuccess]
  exact gaussian_success_positive.trans_le le_self_add

/-- An independent coordinate stream, each with a finite retry budget. -/
noncomputable def jointRetryEvent {d n : Nat} (sets : Fin d → Set ℝ) : Set (Fin d → Fin n → TrialPair) :=
  univ.pi (fun i => retryEvent n (sets i))

theorem joint_retry_event_mass {d n : Nat} (sets : Fin d → Set ℝ) (hs : ∀ i, MeasurableSet (sets i)) :
    (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin n => trialLaw))) (jointRetryEvent sets) =
      retrySuccess n ^ d * (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (univ.pi sets) := by
  rw [jointRetryEvent,Measure.pi_pi,Measure.pi_pi]
  simp_rw [retry_event_mass n _ (hs _)]
  rw [Finset.prod_mul_distrib]
  simp

/-- Scaling an independent standard-normal vector gives exactly the
product of Gaussian measures with the requested coordinate variances. -/
noncomputable def scaleGaussian {d : Nat} (variance : Fin d → ℝ≥0) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i => Real.sqrt (variance i : ℝ) * z i

theorem joint_gaussian_scale_law {d : Nat} (variance : Fin d → ℝ≥0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (scaleGaussian variance) =
      Measure.pi (fun i => gaussianReal 0 (variance i)) := by
  letI : ∀ i : Fin d, SigmaFinite ((gaussianReal 0 1).map (fun z => Real.sqrt (variance i : ℝ)*z)) := by
    intro i
    rw [gaussian_variance_scale]
    infer_instance
  unfold scaleGaussian
  rw [Measure.pi_map_pi (f := fun i z => Real.sqrt (variance i : ℝ)*z) (fun i => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  exact gaussian_variance_scale (variance i)

/-- Use a default value only inside the pushforward of the success-restricted
source. Exhausted draws are removed by restriction, never used as normals. -/
noncomputable def firstGaussianValue (n : Nat) (x : Fin n → TrialPair) : ℝ :=
  (firstGaussian n x).getD 0

theorem first_value_success_preimage (n : Nat) (s : Set ℝ) :
    firstGaussianValue n ⁻¹' s ∩ retryEvent n univ = retryEvent n s := by
  ext x
  cases h : firstGaussian n x <;> simp [firstGaussianValue,retryEvent,h]

theorem first_value_measurable (n : Nat) : Measurable (firstGaussianValue n) := by
  intro s hs
  by_cases h : (0 : ℝ) ∈ s
  · have he : firstGaussianValue n ⁻¹' s = retryEvent n s ∪ (retryEvent n univ)ᶜ := by
      ext x
      cases hx : firstGaussian n x <;> simp [firstGaussianValue,retryEvent,hx,h]
    rw [he]
    exact (retry_event_measurable n s hs).union (retry_event_measurable n univ MeasurableSet.univ).compl
  · have he : firstGaussianValue n ⁻¹' s = retryEvent n s := by
      ext x
      cases hx : firstGaussian n x <;> simp [firstGaussianValue,retryEvent,hx,h]
    rw [he]
    exact retry_event_measurable n s hs

noncomputable def successSource (n : Nat) : Measure (Fin n → TrialPair) :=
  (Measure.pi (fun _ : Fin n => trialLaw)).restrict (retryEvent n univ)

theorem success_source_map (n : Nat) :
    (successSource n).map (firstGaussianValue n) = retrySuccess n • gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply (first_value_measurable n) hs,successSource,
    Measure.restrict_apply (hs.preimage (first_value_measurable n)),first_value_success_preimage,
    retry_event_mass n s hs,Measure.smul_apply,smul_eq_mul]

/-- The subprobability law on the whole vector when ALL coordinate attempts
succeed. Independence is a product-source hypothesis, not a PRNG claim. -/
noncomputable def successVectorSource (d n : Nat) : Measure (Fin d → Fin n → TrialPair) :=
  (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin n => trialLaw))).restrict
    (jointRetryEvent (fun _ : Fin d => univ))

theorem success_vector_source_product (d n : Nat) :
    successVectorSource d n = Measure.pi (fun _ : Fin d => successSource n) := by
  unfold successVectorSource jointRetryEvent successSource
  rw [Measure.restrict_pi_pi]

theorem joint_gaussian_success_law (d n : Nat) :
    (successVectorSource d n).map (fun x i => firstGaussianValue n (x i)) =
      (retrySuccess n ^ d) • Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  rw [success_vector_source_product]
  have hfinite : IsFiniteMeasure (retrySuccess n • gaussianReal 0 1) := by
    constructor
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact (retry_success_le_one n).trans_lt ENNReal.one_lt_top
  letI := hfinite
  have hSigma : SigmaFinite ((successSource n).map (firstGaussianValue n)) := by
    rw [success_source_map]
    infer_instance
  rw [Measure.pi_map_pi (μ := fun _ : Fin d => successSource n)
    (f := fun _ : Fin d => firstGaussianValue n) (hμ := fun _ => hSigma)
    (fun _ => (first_value_measurable n).aemeasurable)]
  simp_rw [success_source_map]
  exact @Measure.pi_eq (Fin d) (fun _ => ℝ) _ _ (fun _ => retrySuccess n • gaussianReal 0 1)
    (fun _ => inferInstance) _ (by
    intro sets hs
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
    simp_rw [Measure.smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    simp)

end AxiomInfer.Probability

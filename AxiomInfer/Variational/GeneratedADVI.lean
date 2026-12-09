import AxiomInfer.Variational.StochasticConvergence
import AxiomInfer.MCMC.HMC.RawRefresh

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Variational
open AxiomInfer.Numerics AxiomInfer.Probability
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

abbrev DrawBatch (A : Type*) (n d : Nat) := Fin n → Fin d → List (GaussianDraw A)

/-- The outer option denotes arithmetic uncertainty; the inner option
is genuine exhaustion of a bounded ideal Gaussian trial stream.
No coordinate or observation is silently dropped. -/
def generatedBatchBox {n d : Nat} (terms parts fuel : Nat) (bs : DrawBatch RatInterval n d) :
    Option (Option (Fin n → Box d)) :=
  (HMC.gatherOptions (fun j => HMC.momentumBox terms parts fuel (fun _ => RatInterval.point 1) (bs j))).map HMC.gatherOptions

noncomputable def idealGeneratedBatch {n d : Nat} (rs : DrawBatch ℝ n d) : Option (Fin n → Vec d) :=
  HMC.gatherOptions (fun j => HMC.generatedMomentum (fun _ => 1) (rs j))

theorem generated_batch_box_sound {n d : Nat} (terms parts fuel : Nat) (bs : DrawBatch RatInterval n d) (rs : DrawBatch ℝ n d)
    (hr : ∀ j i, List.Forall₂ GaussianDrawContains (bs j i) (rs j i))
    (out : Option (Fin n → Box d)) (h : generatedBatchBox terms parts fuel bs = some out) :
    Option.Rel (fun a z => ∀ j, HMC.boxContains (a j) (z j)) out (idealGeneratedBatch rs) := by
  unfold generatedBatchBox at h
  cases hg : HMC.gatherOptions (fun j => HMC.momentumBox terms parts fuel (fun _ => RatInterval.point 1) (bs j)) with
  | none => simp [hg] at h
  | some values =>
    simp [hg] at h
    rw [← h]
    exact HMC.gather_options_rel HMC.boxContains values _ (fun j => HMC.momentum_box_sound terms parts fuel _ _
      (fun _ => rat_point_sound 1) (bs j) (rs j) (hr j) (values j) ((HMC.gather_options_some _ values).mp hg j))

/-- Reuse the same source across precision retries; do not generate a
replacement batch on arithmetic failure. Genuine Gaussian exhaustion
is a separate result, allowing a state-independent no-op if desired. -/
def generatedADVIStep {S : Type*} {n d : Nat} (terms parts fuel : Nat)
    (step : S → (Fin n → Box d) → Option S) (s : S) (bs : DrawBatch RatInterval n d) : Option (Option S) :=
  (generatedBatchBox terms parts fuel bs).bind (fun (result : Option (Fin n → Box d)) =>
    match result with
    | none => some none
    | some z => (step s z).map some)

def generatedMeanField {n d : Nat} (p terms parts fuel : Nat) (eta tol : ℚ)
    (s : MeanFieldState d) (G : Box d → Box d) (bs : DrawBatch RatInterval n d) : Option (Option (MeanFieldState d)) :=
  generatedADVIStep terms parts fuel (fun x z => meanFieldStep p terms parts eta tol x z G) s bs

def generatedFullRank {n d : Nat} (p terms parts fuel : Nat) (eta tol : ℚ)
    (s : FullRankState d) (G : Box d → Box d) (bs : DrawBatch RatInterval n d) : Option (Option (FullRankState d)) :=
  generatedADVIStep terms parts fuel (fun x z => fullRankStep p terms parts eta tol x z G) s bs

theorem generated_advi_success {S : Type*} {n d : Nat} (terms parts fuel : Nat)
    (step : S → (Fin n → Box d) → Option S) (s out : S) (bs : DrawBatch RatInterval n d) (rs : DrawBatch ℝ n d)
    (hr : ∀ j i, List.Forall₂ GaussianDrawContains (bs j i) (rs j i))
    (ho : generatedADVIStep terms parts fuel step s bs = some (some out)) :
    ∃ (noise : Fin n → Box d) (z : Fin n → Vec d), idealGeneratedBatch rs = some z ∧
      (∀ j, HMC.boxContains (noise j) (z j)) ∧ step s noise = some out := by
  unfold generatedADVIStep at ho
  cases hg : generatedBatchBox terms parts fuel bs with
  | none => simp [hg] at ho
  | some result =>
    have hb := generated_batch_box_sound terms parts fuel bs rs hr result hg
    cases result with
    | none => simp [hg] at ho
    | some noise =>
      simp only [hg,Option.bind_some] at ho
      cases hstep : step s noise with
      | none => simp [hstep] at ho
      | some y =>
        simp [hstep] at ho
        subst y
        cases hI : idealGeneratedBatch rs with
        | none => rw [hI] at hb; cases hb
        | some z =>
          rw [hI] at hb
          cases hb with
          | some h => exact ⟨noise,z,rfl,h,hstep⟩

theorem generated_advi_exhaustion {S : Type*} {n d : Nat} (terms parts fuel : Nat)
    (step : S → (Fin n → Box d) → Option S) (s : S) (bs : DrawBatch RatInterval n d) (rs : DrawBatch ℝ n d)
    (hr : ∀ j i, List.Forall₂ GaussianDrawContains (bs j i) (rs j i))
    (ho : generatedADVIStep terms parts fuel step s bs = some none) : idealGeneratedBatch rs = none := by
  unfold generatedADVIStep at ho
  cases hg : generatedBatchBox terms parts fuel bs with
  | none => simp [hg] at ho
  | some result =>
    have hb := generated_batch_box_sound terms parts fuel bs rs hr result hg
    cases result with
    | none =>
      cases hI : idealGeneratedBatch rs with
      | none => rfl
      | some z => rw [hI] at hb; cases hb
    | some noise => cases hstep : step s noise <;> simp [hg,hstep] at ho

/-- The subprobability law on the whole noise batch on genuine success.
Each vector uses its own independent capped trial stream. This is not a
law conditioned on numerical success. -/
noncomputable def batchSuccessSource (n d t : Nat) : Measure (Fin n → Fin d → Fin t → TrialPair) :=
  Measure.pi (fun _ : Fin n => successVectorSource d t)

theorem batch_gaussian_success_law (n d t : Nat) :
    (batchSuccessSource n d t).map (fun x j i => firstGaussianValue t (x j i)) =
      (retrySuccess t ^ d)^n • Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  let ν : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let a := retrySuccess t ^ d
  have ha : a ≤ 1 := HMC.retry_success_pow_le_one t d
  have hfinite : IsFiniteMeasure (a • ν) := by
    constructor
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ha.trans_lt ENNReal.one_lt_top
  letI := hfinite
  have hSigma : SigmaFinite ((successVectorSource d t).map (fun x i => firstGaussianValue t (x i))) := by
    rw [joint_gaussian_success_law]
    change SigmaFinite (a • ν)
    infer_instance
  unfold batchSuccessSource
  have hm : Measurable (fun (x : Fin d → Fin t → TrialPair) i => firstGaussianValue t (x i)) :=
    Measurable.of_eval (fun i => (first_value_measurable t).comp (measurable_pi_apply i))
  rw [Measure.pi_map_pi (μ := fun _ : Fin n => successVectorSource d t)
    (f := fun _ x i => firstGaussianValue t (x i)) (hμ := fun _ => hSigma) (fun _ => hm.aemeasurable)]
  simp_rw [joint_gaussian_success_law]
  change Measure.pi (fun _ : Fin n => a • ν) = a^n • Measure.pi (fun _ : Fin n => ν)
  exact @Measure.pi_eq (Fin n) (fun _ => Fin d → ℝ) _ _ (fun _ => a • ν) (fun _ => inferInstance) _ (by
    intro sets hs
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
    simp_rw [Measure.smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    simp)

/-- A capped source with state-independent genuine exhaustion multiplies
the expected gain by its success probability when exhaustion is a no-op.
Here the actual integral identity follows from the subprobability law;
this arithmetic consequence keeps success probability explicit. -/
theorem capped_ascent_bound (a gain lower : ℝ) (ha : 0 ≤ a) (h : lower ≤ gain) : a*lower ≤ a*gain :=
  mul_le_mul_of_nonneg_left h ha

end AxiomInfer.Variational

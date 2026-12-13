import AxiomInferGaussianProvider.Trial

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Probability Filter
open scoped Topology

/-- Evaluate exactly the supplied finite tape. An unresolved comparison
is outer none, true capped exhaustion is some none. -/
def gaussianSeriesRunBox (terms : Nat) : List (GaussianDraw RatInterval) → Option (Option RatInterval)
  | [] => some none
  | b::bs => match gaussianSeriesTrialBox terms b.negative b.proposalUniform b.acceptUniform with
    | none => none
    | some none => gaussianSeriesRunBox terms bs
    | some (some x) => some (some x)

theorem gaussian_series_run_sound (terms : Nat) (bs : List (GaussianDraw RatInterval))
    (rs : List (GaussianDraw ℝ)) (h : List.Forall₂ GaussianDrawContains bs rs)
    (out : Option RatInterval) (ho : gaussianSeriesRunBox terms bs = some out) :
    Option.Rel (fun box x => Contains box.real x) out (gaussianRun rs) := by
  induction h generalizing out with
  | nil => simp [gaussianSeriesRunBox] at ho; subst out; exact Option.Rel.none
  | cons hbr hrest ih =>
    rename_i b r bs rs
    rw [gaussianSeriesRunBox] at ho
    cases ht : gaussianSeriesTrialBox terms b.negative b.proposalUniform b.acceptUniform with
    | none => simp [ht] at ho
    | some result =>
      have hr := gaussian_series_trial_sound terms b.negative _ _ _ _ hbr.2.1 hbr.2.2 result ht
      rw [hbr.1] at hr
      cases hs : gaussianTrial r.negative r.proposalUniform r.acceptUniform with
      | none =>
        rw [hs] at hr
        cases hr
        simp [ht] at ho
        simpa [gaussianRun,hs] using ih out ho
      | some x =>
        rw [hs] at hr
        cases hr with
        | some hx =>
          simp [ht] at ho
          subst out
          simpa [gaussianRun,hs] using (Option.Rel.some hx : Option.Rel (fun (box : RatInterval) (x : ℝ) => Contains box.real x) (some _) (some x))

/-- Input approximation assumptions on one fixed raw draw, independent
of which precision index is currently tried. -/
def GaussianDrawTightens (b : Nat → GaussianDraw RatInterval) (r : GaussianDraw ℝ) : Prop :=
  (∀ n, (b n).negative = r.negative) ∧
  0 < r.proposalUniform ∧ 0 < r.acceptUniform ∧
  TighteningScalar (fun n => (b n).proposalUniform) r.proposalUniform ∧
  TighteningScalar (fun n => (b n).acceptUniform) r.acceptUniform ∧
  Real.log r.acceptUniform ≠ -((exponentialDraw r.proposalUniform-1)^2/2)

theorem gaussian_series_draw_progress (b : Nat → GaussianDraw RatInterval) (r : GaussianDraw ℝ)
    (h : GaussianDrawTightens b r) :
    GaussianSeriesProgress (fun n => gaussianSeriesTrialBox n (b n).negative (b n).proposalUniform (b n).acceptUniform)
      (gaussianTrial r.negative r.proposalUniform r.acceptUniform) := by
  obtain ⟨hs,hp,ha,hu,hv,hn⟩ := h
  have he : (fun n => gaussianSeriesTrialBox n (b n).negative (b n).proposalUniform (b n).acceptUniform) =
      (fun n => gaussianSeriesTrialBox n r.negative (b n).proposalUniform (b n).acceptUniform) := by
    funext n
    rw [hs n]
  rw [he]
  exact gaussian_series_trial_progress _ _ _ _ _ hp ha hu hv hn

/-- Induction over the original finite list of draws, not over a sequence
of newly sampled tapes. Every accepted output converges; an exhausted
reference tape eventually certifies exhaustion. -/
theorem gaussian_series_run_progress (bs : List (Nat → GaussianDraw RatInterval))
    (rs : List (GaussianDraw ℝ)) (h : List.Forall₂ GaussianDrawTightens bs rs) :
    GaussianSeriesProgress (fun n => gaussianSeriesRunBox n (bs.map (fun b => b n))) (gaussianRun rs) := by
  induction h with
  | nil => simp [GaussianSeriesProgress,gaussianSeriesRunBox,gaussianRun]
  | cons hb hrest ih =>
    rename_i b r bs rs
    have hp := gaussian_series_draw_progress b r hb
    cases ht : gaussianTrial r.negative r.proposalUniform r.acceptUniform with
    | none =>
      rw [ht] at hp
      change ∀ᶠ n in atTop, gaussianSeriesTrialBox n (b n).negative (b n).proposalUniform (b n).acceptUniform = some none at hp
      rw [gaussianRun,ht]
      cases hs : gaussianRun rs with
      | none =>
        rw [hs] at ih
        change ∀ᶠ n in atTop, gaussianSeriesRunBox n (bs.map (fun b => b n)) = some none at ih
        change ∀ᶠ n in atTop, gaussianSeriesRunBox n ((b::bs).map (fun b => b n)) = some none
        filter_upwards [hp,ih] with n h1 h2
        simp [gaussianSeriesRunBox,h1,h2]
      | some x =>
        rw [hs] at ih
        obtain ⟨out,ho,hx⟩ := ih
        refine ⟨out,?_,hx⟩
        filter_upwards [hp,ho] with n h1 h2
        simp [gaussianSeriesRunBox,h1,h2]
    | some x =>
      rw [ht] at hp
      obtain ⟨out,ho,hx⟩ := hp
      rw [gaussianRun,ht]
      refine ⟨out,?_,hx⟩
      filter_upwards [ho] with n h1
      simp [gaussianSeriesRunBox,h1]

end AxiomInfer.Provider

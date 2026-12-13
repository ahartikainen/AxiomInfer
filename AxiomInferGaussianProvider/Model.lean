import AxiomInferGaussianProvider.Vector
import AxiomInferCompletionProvider

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.Probability

/-- Direct-log Gaussian momentum refresh for the same SoftAbs model.
The model-dependent spectral factor still uses the existing certified
oracle; its eventual convergence is a separate obligation. -/
def providerSeriesMomentumRefreshBox {d : Nat} (c : RMRootConfig d) (qb : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) : Option (Option (BoxVec d)) := do
  match ← gaussianSeriesStandardBox c.terms draws with
  | none => return none
  | some z =>
    let f ← providerMomentumFactorBox c qb
    return some (matrixVector c.bits f z)

theorem provider_series_momentum_refresh_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i)) (out : Option (BoxVec d))
    (ho : providerSeriesMomentumRefreshBox c qb bs = some out) :
    Option.Rel boxContains out (providerGeneratedMomentum s q rs) := by
  unfold providerSeriesMomentumRefreshBox at ho
  cases hg : gaussianSeriesStandardBox c.terms bs with
  | none => simp [hg] at ho
  | some v =>
    have hb := gaussian_series_standard_box_sound c.terms bs rs hr v hg
    cases hR : generatedMomentum (fun _ : Fin d => 1) rs with
    | none =>
      rw [hR] at hb
      cases hb
      simp [hg] at ho
      rw [← ho,providerGeneratedMomentum,hR]
      exact Option.Rel.none
    | some x =>
      rw [hR] at hb
      cases hb with
      | some hx =>
        rename_i z
        cases hf : providerMomentumFactorBox c qb with
        | none => simp [hg,hf] at ho
        | some f =>
          simp [hg,hf] at ho
          rw [← ho,providerGeneratedMomentum,hR]
          exact Option.Rel.some (matrix_vector_sound c.bits _ _ _ _
            (provider_momentum_factor_box_sound s c hc qb q hq f hf) hx)

/-- Full fixed-policy completion path with the new Gaussian evaluator
and the new direct logarithm for the independent acceptance draw. -/
def providerSeriesCompletionBox {d : Nat} (c : RMRootConfig d) (policy : RMUniformPolicy d)
    (kr dr : List ℚ) (iterations n : Nat) (q : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) (u : RatInterval) : Option (BoxVec d) :=
  completionPositionFinish q (providerSeriesMomentumRefreshBox c q draws)
    (fun p => do
      let lu ← logSeriesInterval u c.terms
      rmCompletionTransition c policy kr dr iterations n (q,p) lu)

theorem provider_series_completion_box_sound {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hm : ∀ q, DifferentiableAt ℝ s.metric q)
    (policy : RMUniformPolicy d) (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (kr dr : List ℚ) (iterations n : Nat)
    (qb out : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → Fin k → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (ht : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (List.ofFn (rs i)))
    (u : RatInterval) (r : ℝ) (hu : Contains u.real r)
    (ho : providerSeriesCompletionBox c policy kr dr iterations n qb bs u = some out) :
    boxContains out (providerCappedPosition s b n q (rawPairs rs,r)) := by
  classical
  cases hg : providerSeriesMomentumRefreshBox c qb bs with
  | none => simp [providerSeriesCompletionBox,completionPositionFinish,hg] at ho
  | some res =>
    have he := provider_series_momentum_refresh_sound s c hc qb q hq bs _ ht res hg
    rw [provider_raw_momentum_eq s q rs hr] at he
    by_cases h : rawPairs rs ∈ allGaussianSuccess d k
    · rw [ite_eq_left h] at he
      cases he with
      | some hp =>
        rename_i mom
        cases hl : logSeriesInterval u c.terms with
        | none => simp [providerSeriesCompletionBox,completionPositionFinish,hg,hl] at ho
        | some lu =>
          cases hstep : rmCompletionTransition c policy kr dr iterations n (qb,mom) lu with
          | none => simp [providerSeriesCompletionBox,completionPositionFinish,hg,hl,hstep] at ho
          | some a =>
            have heq : a.1 = out := by simpa [providerSeriesCompletionBox,completionPositionFinish,hg,hl,hstep] using ho
            have hs := rm_completion_transition_sound s c hc hm policy b ha hk hd kr dr iterations n
              (qb,mom) a (q,providerPairMomentum s q (rawPairs rs)) ⟨hq,hp⟩ lu (Real.log r)
              (log_series_interval_sound _ _ _ _ hu hl) hstep
            rw [← heq,providerCappedPosition,ite_eq_left h]
            exact hs.1
    · rw [ite_eq_right h] at he
      cases he
      have heq : qb = out := by simpa [providerSeriesCompletionBox,completionPositionFinish,hg] using ho
      rw [← heq,providerCappedPosition,ite_eq_right h]
      exact hq

end AxiomInfer.Provider

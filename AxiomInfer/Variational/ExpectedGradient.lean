import AxiomInfer.Variational.NumericalGradient
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
namespace AxiomInfer.Variational

open MeasureTheory
open scoped Topology BigOperators

/-- The expected mean-field objective, up to a constant independent of
variational parameters. The noise measure is fixed as the parameters vary. -/
noncomputable def meanFieldDirectional {d : Nat} (model : Model d) (mu s dm ds : Vec d)
    (g : Vec d → Vec d) (e : Vec d) : ℝ :=
  let theta := meanFieldTheta mu s e
  (∑ i,g theta i*dm i) + ∑ i,(g theta i*Real.exp (s i)*e i+1)*ds i

/-- Differentiation under the actual reparameterized expectation. The
integrable local Lipschitz envelope and measurable/integrable sample
conditions are model-specific obligations, not assumptions of unbiasedness. -/
theorem mean_field_expected_derivative {d : Nat} (model : Model d) (mu s dm ds : Vec d)
    (g : Vec d → Vec d) (nu : Measure (Vec d)) (region : Set ℝ) (bound : Vec d → ℝ)
    (hs : region ∈ 𝓝 (0 : ℝ))
    (hmeas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun e => meanFieldSample model
      (fun i => mu i+t*dm i) (fun i => s i+t*ds i) e) nu)
    (hint : Integrable (meanFieldSample model mu s) nu)
    (hgmeas : AEStronglyMeasurable (meanFieldDirectional model mu s dm ds g) nu)
    (hlip : ∀ᵐ e ∂nu, LipschitzOnWith (Real.nnabs (bound e))
      (fun t : ℝ => meanFieldSample model (fun i => mu i+t*dm i) (fun i => s i+t*ds i) e) region)
    (hb : Integrable bound nu)
    (hg : ∀ᵐ e ∂nu, GradientAt model (meanFieldTheta mu s e) (g (meanFieldTheta mu s e))) :
    Integrable (meanFieldDirectional model mu s dm ds g) nu ∧
      HasDerivAt (fun t : ℝ => ∫ e, meanFieldSample model (fun i => mu i+t*dm i) (fun i => s i+t*ds i) e ∂nu)
        (∫ e, meanFieldDirectional model mu s dm ds g e ∂nu) 0 := by
  apply hasDerivAt_integral_of_dominated_loc_of_lip (bound := bound) hs hmeas
  · simpa using hint
  · exact hgmeas
  · exact hlip
  · exact hb
  · filter_upwards [hg] with e h
    exact mean_field_sample_derivative model mu s e dm ds _ h

noncomputable def fullRankDirectional {d : Nat} (model : Model d) (mu s dm ds : Vec d)
    (lower dlower : Fin d → Fin d → ℝ) (g : Vec d → Vec d) (e : Vec d) : ℝ :=
  let theta := fullRankTheta mu s e lower
  (∑ i,g theta i*(dm i+∑ j,factorTangent s ds dlower i j*e j)) + ∑ i,ds i

theorem full_rank_expected_derivative {d : Nat} (model : Model d) (mu s dm ds : Vec d)
    (lower dlower : Fin d → Fin d → ℝ) (g : Vec d → Vec d) (nu : Measure (Vec d)) (region : Set ℝ)
    (bound : Vec d → ℝ) (hs : region ∈ 𝓝 (0 : ℝ))
    (hmeas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun e => fullRankSample model
      (fun i => mu i+t*dm i) (fun i => s i+t*ds i) e (fun i j => lower i j+t*dlower i j)) nu)
    (hint : Integrable (fun e => fullRankSample model mu s e lower) nu)
    (hgmeas : AEStronglyMeasurable (fullRankDirectional model mu s dm ds lower dlower g) nu)
    (hlip : ∀ᵐ e ∂nu, LipschitzOnWith (Real.nnabs (bound e))
      (fun t : ℝ => fullRankSample model (fun i => mu i+t*dm i) (fun i => s i+t*ds i) e
        (fun i j => lower i j+t*dlower i j)) region)
    (hb : Integrable bound nu)
    (hg : ∀ᵐ e ∂nu, GradientAt model (fullRankTheta mu s e lower) (g (fullRankTheta mu s e lower))) :
    Integrable (fullRankDirectional model mu s dm ds lower dlower g) nu ∧
      HasDerivAt (fun t : ℝ => ∫ e, fullRankSample model (fun i => mu i+t*dm i) (fun i => s i+t*ds i) e
        (fun i j => lower i j+t*dlower i j) ∂nu)
        (∫ e, fullRankDirectional model mu s dm ds lower dlower g e ∂nu) 0 := by
  apply hasDerivAt_integral_of_dominated_loc_of_lip (bound := bound) hs hmeas
  · simpa using hint
  · exact hgmeas
  · exact hlip
  · exact hb
  · filter_upwards [hg] with e h
    exact full_rank_sample_derivative model mu s e dm ds _ lower dlower h

/-- Averaging any finite number of integrable gradient draws with the
correct marginals is unbiased. Independence is not needed for this mean
identity (it is needed for usual variance-reduction claims). -/
theorem marginal_average_unbiased {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (mu : Measure S) (nu : Measure P) (n : Nat) (hn : 0 < n)
    (draw : Fin n → S → P) (hdraw : ∀ i, MeasurePreserving (draw i) mu nu)
    (g : P → ℝ) (hg : Integrable g nu) :
    (∫ x, (∑ i,g (draw i x))/(n : ℝ) ∂mu) = ∫ e, g e ∂nu := by
  have hi : ∀ i : Fin n, Integrable (fun x => g (draw i x)) mu := fun i => (hdraw i).integrable_comp_of_integrable hg
  have he (i : Fin n) : (∫ x, g (draw i x) ∂mu) = ∫ e, g e ∂nu := by
    rw [← (hdraw i).map_eq]
    exact (integral_map (hdraw i).measurable.aemeasurable (by rw [(hdraw i).map_eq]; exact hg.aestronglyMeasurable)).symm
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (n : ℝ) ≠ 0 by positivity]

end AxiomInfer.Variational

import AxiomInferL4Campaign.RawSource
import AxiomInfer.SMC.ResamplingResolution
import AxiomInfer.SMC.NumericalResampling

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Provider AxiomInfer.Probability AxiomInfer.SMC MeasureTheory Set Filter
open scoped Topology

/-- Use the same measurable dyadic source as the Gaussian evaluator,
not an assumed sequence of unrelated uniforms. The weight oracle still
has to be proved convergent for the actual SMC model. -/
theorem categorical_fixed_uniform_ae (b : Nat → Nat → RatInterval) (w : Nat → ℝ) (n : Nat)
    (hb : ∀ i, TighteningScalar (fun p => b p i) (w i)) (ht : 0 < realPrefix w n) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ico 0 1)),
      ∀ᶠ p in atTop, (boxRealSelect p (b p) n (uniformBox p r)).isSome = true :=
  real_resampling_ae b w n (fun r p => uniformBox p r) hb ht
    (Filter.Eventually.of_forall uniform_box_tightening)

/-- The actual normalized-weight evaluator eventually returns a
convergent enclosure when the true total weight is strictly positive.
Zero-total extinction must be certified by a separate branch. -/
theorem smc_normalized_tightening {d : Nat} (a : Nat → Fin d → RatInterval) (w : Fin d → ℝ)
    (hw : ∀ i, TighteningScalar (fun n => a n i) (w i)) (ht : 0 < ∑ i, w i) (i : Fin d) :
    ∃ b : Nat → RatInterval, (∀ᶠ p in atTop, normalizedBox p (a p) i = some (b p)) ∧
      TighteningScalar b (AxiomInfer.SMC.normalize w i) := by
  simpa [normalizedBox,AxiomInfer.SMC.normalize,AxiomInfer.SMC.total] using positive_div_tightening
    (fun p => a p i) (fun p => vectorSum p d (a p)) (w i) (∑ j, w j) ht (hw i)
      (vector_sum_tightening d a w hw)

end AxiomInfer.Campaign

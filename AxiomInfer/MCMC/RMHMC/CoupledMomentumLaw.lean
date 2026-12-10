import AxiomInfer.MCMC.RMHMC.CoupledMomentum

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The probability-law reference uses the same canonical factor as the
interval implementation, with independent standard-normal coordinates. -/
noncomputable def coupledGaussianLaw {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) : Measure (Vec d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (coupledMomentumFactor e alpha q).mulVec

theorem coupled_momentum_linear_measurable {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) :
    Measurable (coupledMomentumFactor e alpha q).mulVec := by
  let f : Vec d →ₗ[ℝ] Vec d := Matrix.toLin' (coupledMomentumFactor e alpha q)
  exact f.continuous_of_finiteDimensional.measurable

theorem coupled_gaussian_probability {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) :
    IsProbabilityMeasure (coupledGaussianLaw e alpha q) := by
  unfold coupledGaussianLaw
  constructor
  rw [Measure.map_apply (coupled_momentum_linear_measurable e alpha q) MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- Capped Gaussian success is a constant mass times the exact linear
Gaussian law. Rejection exhaustion does not depend on q or the metric. -/
theorem coupled_momentum_success_law {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) (n : Nat) :
    (successVectorSource d n).map (fun r => (coupledMomentumFactor e alpha q).mulVec
      (fun i => firstGaussianValue n (r i))) = (retrySuccess n ^ d) • coupledGaussianLaw e alpha q := by
  have hfirst : Measurable (fun (r : Fin d → Fin n → TrialPair) i => firstGaussianValue n (r i)) :=
    Measurable.of_eval fun i => (first_value_measurable n).comp (measurable_pi_apply i)
  have hf := coupled_momentum_linear_measurable e alpha q
  change (successVectorSource d n).map ((coupledMomentumFactor e alpha q).mulVec ∘
    (fun (r : Fin d → Fin n → TrialPair) i => firstGaussianValue n (r i))) = _
  rw [← Measure.map_map hf hfirst,joint_gaussian_success_law,Measure.map_smul]
  · rfl
  · exact hf.aemeasurable

end AxiomInfer.RMHMC

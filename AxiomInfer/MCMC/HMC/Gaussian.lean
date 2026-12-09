import AxiomInfer.MCMC.HMC.Kernel
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open scoped ENNReal NNReal Real BigOperators

namespace AxiomInfer.HMC

open MeasureTheory ProbabilityTheory

/-- Diagonal mass variances, each strictly positive. Velocity is M^-1 p. -/
structure DiagonalMass (d : Nat) where
  variance : Fin d → ℝ≥0
  positive : ∀ i, 0 < variance i

noncomputable def diagonalVelocity {d : Nat} (m : DiagonalMass d) (p : Vec d) : Vec d :=
  fun i => p i / (m.variance i : ℝ)

noncomputable def diagonalNormalizer {d : Nat} (m : DiagonalMass d) : ℝ :=
  ∏ i, (Real.sqrt (2 * Real.pi * (m.variance i : ℝ)))⁻¹

theorem diagonal_velocity_measurable {d : Nat} (m : DiagonalMass d) : Measurable (diagonalVelocity m) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).div measurable_const

theorem diagonal_velocity_odd {d : Nat} (m : DiagonalMass d) (p : Vec d) :
    diagonalVelocity m (-p) = -diagonalVelocity m p := by
  funext i
  simp [diagonalVelocity, neg_div]

theorem diagonal_normalizer_positive {d : Nat} (m : DiagonalMass d) : 0 < diagonalNormalizer m := by
  unfold diagonalNormalizer
  apply Finset.prod_pos
  intro i _
  have hv : 0 < (m.variance i : ℝ) := by exact_mod_cast m.positive i
  positivity

theorem diagonal_kinetic_positive {d : Nat} (m : DiagonalMass d) (p : Vec d) (i : Fin d)
    (hi : p i ≠ 0) : 0 < dot p (diagonalVelocity m p) / 2 := by
  have hn : ∀ j : Fin d, 0 ≤ p j * (p j / (m.variance j : ℝ)) := by
    intro j
    rw [← mul_div_assoc, ← pow_two]
    positivity
  have hp : 0 < p i * (p i / (m.variance i : ℝ)) := by
    rw [← mul_div_assoc, ← pow_two]
    exact div_pos (sq_pos_of_ne_zero hi) (by exact_mod_cast m.positive i)
  unfold dot diagonalVelocity
  exact div_pos (lt_of_lt_of_le hp (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))) (by norm_num)

/-- The diagonal Boltzmann density factorizes pointwise into the normalized
one-dimensional Gaussian densities, not just up to proportionality. -/
theorem diagonal_density_factor {d : Nat} (m : DiagonalMass d) (p : Vec d) :
    boltzmannWeight (fun z => dot z (diagonalVelocity m z) / 2) (diagonalNormalizer m) p =
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 (m.variance i) (p i)) := by
  unfold boltzmannWeight diagonalNormalizer dot diagonalVelocity gaussianPDFReal
  congr 1
  simp only [sub_zero]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  congr 1
  ring

/-- The exact momentum law is the product of independent Gaussians.
Proof on all measurable rectangles uses Mathlib's product integral theorem. -/
theorem diagonal_momentum_product {d : Nat} (m : DiagonalMass d) :
    momentumLaw (diagonalVelocity m) (diagonalNormalizer m) =
      Measure.pi (fun i => gaussianReal 0 (m.variance i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hset : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  let f : Fin d → ℝ → ℝ := fun i => (s i).indicator (gaussianPDFReal 0 (m.variance i))
  have hf : ∀ i, Integrable (f i) volume := fun i =>
    (integrable_gaussianPDFReal _ _).indicator (hs i)
  have hprod : Integrable (fun x : Vec d => ∏ i, f i (x i)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod hf
  have hnon : ∀ x : Vec d, 0 ≤ ∏ i, f i (x i) := by
    intro x
    apply Finset.prod_nonneg
    intro i _
    unfold f
    exact Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _
  have he : (Set.univ.pi s).indicator
      (fun x : Vec d => ∏ i, gaussianPDFReal 0 (m.variance i) (x i)) =
      fun x : Vec d => ∏ i, f i (x i) := by
    classical
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro i _
      exact (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hn : ∃ i : Fin d, x i ∉ s i := by
        simpa [Set.mem_univ_pi, not_forall] using hx
      obtain ⟨i, hi⟩ := hn
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Set.indicator_of_notMem hi _
  unfold momentumLaw
  rw [withDensity_apply _ hset]
  simp_rw [diagonal_density_factor]
  rw [← lintegral_indicator hset]
  have hi : (Set.univ.pi s).indicator
      (fun x : Vec d => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (m.variance i) (x i))) =
      fun x : Vec d => ENNReal.ofReal (∏ i, f i (x i)) := by
    funext x
    rw [← congrFun he x]
    by_cases hx : x ∈ Set.univ.pi s <;> simp [hx]
  rw [hi, ← ofReal_integral_eq_lintegral_ofReal hprod (ae_of_all _ hnon),
    integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [gaussianReal_apply_eq_integral 0 (ne_of_gt (m.positive i)), ← integral_indicator (hs i)]
  · intro i _
    apply integral_nonneg
    intro x
    unfold f
    exact Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _

theorem diagonal_momentum_probability {d : Nat} (m : DiagonalMass d) :
    IsProbabilityMeasure (momentumLaw (diagonalVelocity m) (diagonalNormalizer m)) := by
  rw [diagonal_momentum_product]
  infer_instance

/-- Invariance for the actual diagonal-mass exact HMC kernel, with the
momentum normalization premise discharged by the Gaussian product proof. -/
theorem diagonal_hmc_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d)
    (eps : ℝ) (steps : Nat) (cQ : ℝ) (hcQ : 0 ≤ cQ) [IsProbabilityMeasure (targetLaw model cQ)] :
    (hmcKernel model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m)
      eps steps cQ (diagonalNormalizer m)).Invariant (targetLaw model cQ) := by
  let := diagonal_momentum_probability m
  exact hmc_kernel_invariant model hm grad _ hg _ (diagonal_velocity_odd m) eps steps cQ _ hcQ

theorem diagonal_hmc_reversible {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d)
    (eps : ℝ) (steps : Nat) (cQ : ℝ) (hcQ : 0 ≤ cQ) [IsProbabilityMeasure (targetLaw model cQ)] :
    (hmcKernel model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m)
      eps steps cQ (diagonalNormalizer m)).IsReversible (targetLaw model cQ) := by
  let := diagonal_momentum_probability m
  exact hmc_kernel_reversible model hm grad _ hg _ (diagonal_velocity_odd m) eps steps cQ _ hcQ

end AxiomInfer.HMC

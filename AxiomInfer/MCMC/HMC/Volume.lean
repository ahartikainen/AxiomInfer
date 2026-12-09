import AxiomInfer.MCMC.HMC.Specification
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false

namespace AxiomInfer.HMC

open MeasureTheory MeasureTheory.Measure

/-- A measurable position-dependent momentum kick preserves product measure.
No differentiability or gradient correctness is required for this property. -/
theorem kick_preserves {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    [MeasurableAdd₂ V] (μ : Measure V) [SFinite μ] [IsAddRightInvariant μ]
    (g : V → V) (hg : Measurable g) :
    MeasurePreserving (kick g) (μ.prod μ) (μ.prod μ) := by
  change MeasurePreserving (fun z : V × V => (z.1, z.2 + g z.1)) _ _
  apply (MeasurePreserving.id μ).skew_product (g := fun q p => p + g q)
  · exact measurable_snd.add (hg.comp measurable_fst)
  · exact Filter.Eventually.of_forall (fun q => map_add_right_eq_self μ (g q))

/-- The drift is the same shear with the two coordinate roles exchanged. -/
theorem drift_preserves {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    [MeasurableAdd₂ V] (μ : Measure V) [SFinite μ] [IsAddRightInvariant μ]
    (v : V → V) (hv : Measurable v) :
    MeasurePreserving (drift v) (μ.prod μ) (μ.prod μ) := by
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := measurePreserving_swap
  change MeasurePreserving (fun z : Phase V => (z.1 + v z.2, z.2)) _ _
  simpa [Function.comp_def, kick] using
    hs.comp ((kick_preserves μ v hv).comp hs)

/-- Momentum reversal preserves the product of a measure with itself when
that measure is invariant under negation. -/
theorem flip_preserves {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    [MeasurableNeg V] (μ : Measure V) [SFinite μ] [IsNegInvariant μ] :
    MeasurePreserving (flip : Phase V → Phase V) (μ.prod μ) (μ.prod μ) := by
  change MeasurePreserving (fun z : V × V => (z.1, -z.2)) _ _
  exact (MeasurePreserving.id μ).skew_product (g := fun _ p => -p)
    (measurable_neg.comp measurable_snd)
    (Filter.Eventually.of_forall (fun _ => map_neg_eq_self μ))

theorem leapfrog_preserves {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    [MeasurableAdd₂ V] (μ : Measure V) [SFinite μ] [IsAddRightInvariant μ]
    (g v : V → V) (hg : Measurable g) (hv : Measurable v) :
    MeasurePreserving (leapfrog g v) (μ.prod μ) (μ.prod μ) := by
  change MeasurePreserving (kick g ∘ drift v ∘ kick g) _ _
  exact (kick_preserves μ g hg).comp ((drift_preserves μ v hv).comp (kick_preserves μ g hg))

theorem integrate_preserves {V : Type*} [AddCommGroup V] [MeasurableSpace V]
    [MeasurableAdd₂ V] (μ : Measure V) [SFinite μ] [IsAddRightInvariant μ]
    (g v : V → V) (hg : Measurable g) (hv : Measurable v) (n : Nat) :
    MeasurePreserving (integrate g v n) (μ.prod μ) (μ.prod μ) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    simpa [integrate, Function.comp_def] using (leapfrog_preserves μ g v hg hv).comp ih

/-- Product Lebesgue measure on the actual finite-dimensional real phase
space. This certifies the exact proposal, not floating-point shears. -/
theorem trajectory_preserves_volume {d : Nat} (eps : ℝ) (steps : Nat)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity) :
    MeasurePreserving (trajectoryProposal eps steps grad velocity)
      ((volume : Measure (Vec d)).prod volume) ((volume : Measure (Vec d)).prod volume) := by
  have hk : Measurable (halfKick eps grad) := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul ((measurable_pi_apply i).comp hg)
  have hd : Measurable (fullDrift eps velocity) := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul ((measurable_pi_apply i).comp hv)
  change MeasurePreserving (flip ∘ integrate (halfKick eps grad) (fullDrift eps velocity) steps) _ _
  exact (flip_preserves (volume : Measure (Vec d))).comp
      (integrate_preserves volume (halfKick eps grad) (fullDrift eps velocity) hk hd steps)

end AxiomInfer.HMC

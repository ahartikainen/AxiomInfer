import AxiomInfer.MCMC.NUTS.DynamicKernel
import AxiomInfer.MCMC.HMC.Gaussian

set_option autoImplicit false
namespace AxiomInfer.NUTS

open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

theorem admissible_measurable {S : Type*} [MeasurableSpace S] (test : S → Nat → Nat → Bool)
    (ht : ∀ d k, Measurable (fun a => test a d k)) (d k : Nat) :
    Measurable (fun a => admissible (test a) d k) := by
  induction d generalizing k with
  | zero => exact measurable_const
  | succ d ih =>
    let band : Bool × Bool → Bool := fun x => x.1 && x.2
    exact (measurable_of_finite band).comp (((measurable_of_finite band).comp ((ht _ _).prodMk (ih (2*k)))).prodMk (ih (2*k+1)))

theorem stop_depth_measurable {S : Type*} [MeasurableSpace S] (test : S → Nat → Nat → Bool)
    (ht : ∀ d k, Measurable (fun a => test a d k)) (D i : Nat) :
    Measurable (fun a => stopDepth (test a) i D) := by
  induction D with
  | zero => exact measurable_const
  | succ d ih =>
    exact measurable_const.ite ((admissible_measurable test ht (d+1) (ancestor (d+1) i)) (MeasurableSet.singleton true)) ih

theorem stopped_block_measurable {S : Type*} [MeasurableSpace S] (test : S → Nat → Nat → Bool)
    (ht : ∀ d k, Measurable (fun a => test a d k)) (D i j : Nat) :
    Measurable (fun a => sameStopped (test a) D i j) := by
  simp only [sameStopped, grow_depth_eq_stop]
  exact (measurable_of_countable (fun n : Nat => decide (ancestor n i = ancestor n j))).comp (stop_depth_measurable test ht D i)

/-- The actual signed leapfrog (without momentum flip) is a measurable
 bijection; the inverse changes the signs of both shear increments. -/
noncomputable def leapfrogEquiv {d : Nat} (g v : Vec d → Vec d) (hg : Measurable g) (hv : Measurable v) :
    Phase (Vec d) ≃ᵐ Phase (Vec d) where
  toFun := leapfrog g v
  invFun := leapfrog (fun q => -g q) (fun p => -v p)
  left_inv := leapfrog_inverse g v
  right_inv := by
    intro z
    simpa only [neg_neg] using leapfrog_inverse (fun q => -g q) (fun p => -v p) z
  measurable_toFun := (leapfrog_preserves (volume : Measure (Vec d)) g v hg hv).measurable
  measurable_invFun := (leapfrog_preserves (volume : Measure (Vec d)) (fun q => -g q) (fun p => -v p) hg.neg hv.neg).measurable

noncomputable def shiftPower {S : Type*} [MeasurableSpace S] (step : S ≃ᵐ S) : Nat → S ≃ᵐ S
  | 0 => MeasurableEquiv.refl S
  | n+1 => (shiftPower step n).trans step

theorem shift_power_preserves {S : Type*} [MeasurableSpace S] (step : S ≃ᵐ S) (μ : Measure S)
    (h : MeasurePreserving step μ μ) (n : Nat) : MeasurePreserving (shiftPower step n) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih => exact h.comp ih

/-- Sum of momenta over the canonical ordered node, not relative to the
 root. The node test is symmetric with respect to the choice of root. -/
noncomputable def nodeMomentum {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d))
    (a : Phase (Vec d)) (depth block : Nat) : Vec d :=
  fun i => ∑ j ∈ Finset.range (2^depth), (shiftPower step (block*2^depth+j) a).2 i

noncomputable def nodeTest {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d))
    (velocity : Vec d → Vec d) (a : Phase (Vec d)) (depth block : Nat) : Bool :=
  decide (0 ≤ dot (velocity (shiftPower step (block*2^depth) a).2) (nodeMomentum step a depth block) ∧
          0 ≤ dot (velocity (shiftPower step (block*2^depth+2^depth-1) a).2) (nodeMomentum step a depth block))

theorem node_momentum_measurable {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d)) (depth block : Nat) :
    Measurable (fun a => nodeMomentum step a depth block) := by
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply i).comp (measurable_snd.comp (shiftPower step _).measurable)

theorem node_test_measurable {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d)) (velocity : Vec d → Vec d)
    (hv : Measurable velocity) (depth block : Nat) : Measurable (fun a => nodeTest step velocity a depth block) := by
  have hm := node_momentum_measurable step depth block
  have hdot (n : Nat) : Measurable (fun a => dot (velocity (shiftPower step n a).2) (nodeMomentum step a depth block)) := by
    unfold dot
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hv.comp (measurable_snd.comp (shiftPower step n).measurable))).mul ((measurable_pi_apply i).comp hm)
  apply measurable_to_bool
  change MeasurableSet {a | decide (_ ∧ _) = true}
  simp only [decide_eq_true_eq]
  exact (measurableSet_le measurable_const (hdot (block*2^depth))).inter (measurableSet_le measurable_const (hdot (block*2^depth+2^depth-1)))

noncomputable def hamiltonianWindow {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d))
    (velocity : Vec d → Vec d) (hv : Measurable velocity) (D : Nat) : WindowOps (Phase (Vec d)) D where
  shift := fun i => shiftPower step i.val
  test := nodeTest step velocity
  measurableBlock := fun i j => stopped_block_measurable _ (node_test_measurable step velocity hv) D i.val j.val

/-- Continuous exact dynamic HMC with the conservative NUTS-style stopping
 rule. This is not Stan's biased progressive multinomial algorithm. -/
noncomputable def conservativeNutsPhase {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (D : Nat) (c : ℝ) : Kernel (Phase (Vec d)) (Phase (Vec d)) :=
  let g := halfKick eps grad
  let v := fullDrift eps velocity
  let hg' : Measurable g := Measurable.of_eval (fun i => measurable_const.mul ((measurable_pi_apply i).comp hg))
  let hv' : Measurable v := Measurable.of_eval (fun i => measurable_const.mul ((measurable_pi_apply i).comp hv))
  dynamicKernel (hamiltonianWindow (leapfrogEquiv g v hg' hv') velocity hv D)
    (fun z => c * Real.exp (-energy model velocity z)) ((measurable_const.mul (energy_measurable model velocity hm hv).neg.exp))

theorem conservative_nuts_markov {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (D : Nat) (c : ℝ) (hc : 0 < c) :
    IsMarkovKernel (conservativeNutsPhase model hm grad velocity hg hv eps D c) := by
  unfold conservativeNutsPhase
  apply dynamic_kernel_markov
  intro z
  exact mul_pos hc (Real.exp_pos _)

theorem conservative_nuts_phase_reversible {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (D : Nat) (c : ℝ) (hc : 0 < c) :
    (conservativeNutsPhase model hm grad velocity hg hv eps D c).IsReversible
      (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (energy model velocity) c)) := by
  unfold conservativeNutsPhase boltzmannWeight
  apply dynamic_kernel_reversible
  · intro z
    exact mul_pos hc (Real.exp_pos _)
  · intro i
    apply shift_power_preserves
    apply leapfrog_preserves (volume : Measure (Vec d))
    · exact Measurable.of_eval (fun i => measurable_const.mul ((measurable_pi_apply i).comp hg))
    · exact Measurable.of_eval (fun i => measurable_const.mul ((measurable_pi_apply i).comp hv))

theorem conservative_nuts_phase_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (D : Nat) (c : ℝ) (hc : 0 < c) :
    (conservativeNutsPhase model hm grad velocity hg hv eps D c).Invariant
      (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (energy model velocity) c)) := by
  letI := conservative_nuts_markov model hm grad velocity hg hv eps D c hc
  exact (conservative_nuts_phase_reversible model hm grad velocity hg hv eps D c hc).invariant

/-- Actual position kernel with independent normalized diagonal Gaussian
 momentum refresh, followed by the stopped-dyadic phase transition. -/
noncomputable def conservativeNuts {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d) (eps : ℝ) (D : Nat) (cQ : ℝ) :
    Kernel (Vec d) (Vec d) :=
  positionKernel (momentumLaw (diagonalVelocity m) (diagonalNormalizer m))
    (conservativeNutsPhase model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m) eps D (cQ*diagonalNormalizer m))

theorem conservative_nuts_position_reversible {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d) (eps : ℝ) (D : Nat) (cQ : ℝ)
    (hcQ : 0 < cQ) [IsProbabilityMeasure (targetLaw model cQ)] :
    (conservativeNuts model hm grad hg m eps D cQ).IsReversible (targetLaw model cQ) := by
  letI := diagonal_momentum_probability m
  unfold conservativeNuts
  apply position_kernel_reversible
  rw [phase_law_factor model hm _ (diagonal_velocity_measurable m) cQ _ hcQ.le]
  exact conservative_nuts_phase_reversible model hm grad _ hg (diagonal_velocity_measurable m) eps D _ (mul_pos hcQ (diagonal_normalizer_positive m))

theorem conservative_nuts_position_invariant {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad : Vec d → Vec d) (hg : Measurable grad) (m : DiagonalMass d) (eps : ℝ) (D : Nat) (cQ : ℝ)
    (hcQ : 0 < cQ) [IsProbabilityMeasure (targetLaw model cQ)] :
    (conservativeNuts model hm grad hg m eps D cQ).Invariant (targetLaw model cQ) := by
  letI := diagonal_momentum_probability m
  letI := conservative_nuts_markov model hm grad (diagonalVelocity m) hg (diagonal_velocity_measurable m) eps D _ (mul_pos hcQ (diagonal_normalizer_positive m))
  letI : IsMarkovKernel (conservativeNuts model hm grad hg m eps D cQ) := position_kernel_markov _ _
  exact (conservative_nuts_position_reversible model hm grad hg m eps D cQ hcQ).invariant

end AxiomInfer.NUTS

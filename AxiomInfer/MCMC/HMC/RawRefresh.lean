import AxiomInfer.MCMC.HMC.CappedRefresh

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.HMC

open AxiomInfer.Probability AxiomInfer.Numerics Set
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

/-- Connect the signed, inverse-log executable inputs to the pair-source
probability model. All original uniforms must lie in (0,1]. -/
def ValidGaussianDraw (r : GaussianDraw ℝ) : Prop :=
  r.proposalUniform ∈ Ioc 0 1 ∧ r.acceptUniform ∈ Ioc 0 1

noncomputable def asTrialPair (r : GaussianDraw ℝ) : TrialPair :=
  (laplaceDraw r.negative r.proposalUniform,r.acceptUniform)

theorem raw_trial_pair_eq (r : GaussianDraw ℝ) (hr : ValidGaussianDraw r) :
    gaussianTrial r.negative r.proposalUniform r.acceptUniform =
      if (asTrialPair r).2 ≤ gaussianAccept (asTrialPair r).1 then some (asTrialPair r).1 else none := by
  unfold asTrialPair
  dsimp only
  have he := gaussian_trial_accept_iff r.negative r.proposalUniform r.acceptUniform hr.1 hr.2
  by_cases h : r.acceptUniform ≤ gaussianAccept (laplaceDraw r.negative r.proposalUniform)
  · rw [if_pos h]
    exact he.mpr h
  · rw [if_neg h]
    unfold gaussianTrial
    split
    next hh =>
      have ht : gaussianTrial r.negative r.proposalUniform r.acceptUniform = some (asTrialPair r).1 := by
        simp [gaussianTrial,hh,asTrialPair]
      exact (h (he.mp ht)).elim
    next => rfl

theorem raw_run_pair_eq (n : Nat) (rs : Fin n → GaussianDraw ℝ) (hr : ∀ i, ValidGaussianDraw (rs i)) :
    gaussianRun (List.ofFn rs) = firstGaussian n (fun i => asTrialPair (rs i)) := by
  induction n with
  | zero => simp [List.ofFn_zero,gaussianRun,firstGaussian]
  | succ n ih =>
    rw [List.ofFn_succ,gaussianRun,raw_trial_pair_eq _ (hr 0),firstGaussian]
    by_cases h : (asTrialPair (rs 0)).2 ≤ gaussianAccept (asTrialPair (rs 0)).1
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
      exact ih _ (fun i => hr i.succ)

noncomputable def rawPairs {d n : Nat} (rs : Fin d → Fin n → GaussianDraw ℝ) : RetryStream d n :=
  fun i j => asTrialPair (rs i j)

theorem all_success_iff {d n : Nat} (rs : RetryStream d n) :
    rs ∈ allGaussianSuccess d n ↔ ∀ i, ∃ y, firstGaussian n (rs i) = some y := by
  simp [allGaussianSuccess,jointRetryEvent,retryEvent,Set.mem_univ_pi]

/-- Pointwise equality of the exact signed-uniform and product-source
momentum algorithms, including the zero-coordinate and zero-budget cases. -/
theorem raw_momentum_pair_eq {d n : Nat} (m : DiagonalMass d) (rs : Fin d → Fin n → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) :
    generatedMomentum (fun i => (m.variance i : ℝ)) (fun i => List.ofFn (rs i)) =
      if rawPairs rs ∈ allGaussianSuccess d n then some (pairMomentum m (rawPairs rs)) else none := by
  classical
  have he : ∀ i, scaledGaussian (m.variance i : ℝ) (List.ofFn (rs i)) =
      (firstGaussian n (rawPairs rs i)).map (fun z => Real.sqrt (m.variance i : ℝ)*z) := by
    intro i
    rw [scaledGaussian,raw_run_pair_eq n (rs i) (hr i)]
    rfl
  by_cases h : rawPairs rs ∈ allGaussianSuccess d n
  · rw [if_pos h,generatedMomentum,gather_options_some]
    intro i
    obtain ⟨y,hy⟩ := (all_success_iff (rawPairs rs)).mp h i
    rw [he i,hy]
    simp [pairMomentum,scaleGaussian,firstGaussianValue,hy]
  · rw [if_neg h,generatedMomentum,gather_options_none]
    have hn : ¬ ∀ i, ∃ y, firstGaussian n (rawPairs rs i) = some y := fun h' => h ((all_success_iff (rawPairs rs)).mpr h')
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,?_⟩
    rw [he i]
    cases hh : firstGaussian n (rawPairs rs i) with
    | none => rfl
    | some y => exact (hi y hh).elim

theorem raw_position_pair_eq {d n : Nat} (model : Model d) (grad : Vec d → Vec d) (m : DiagonalMass d)
    (eps : ℝ) (steps : Nat) (q : Vec d) (rs : Fin d → Fin n → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (u : ℝ) :
    generatedPosition steps (halfKick eps grad) (fullDrift eps (diagonalVelocity m)) (energy model (diagonalVelocity m))
      q (fun i => (m.variance i : ℝ)) (fun i => List.ofFn (rs i)) u =
      cappedPairPosition model grad m eps steps q (rawPairs rs,u) := by
  rw [generatedPosition,raw_momentum_pair_eq m rs hr]
  by_cases h : rawPairs rs ∈ allGaussianSuccess d n <;>
    simp [h,cappedPairPosition,uniformPosition]

/-- The executable HMC update encloses the same mathematical transition
whose independent-product law is proved by capped_pair_position_law. -/
theorem raw_position_box_capped_sound {d n : Nat} (model : Model d) (grad : Vec d → Vec d) (m : DiagonalMass d)
    (eps : ℝ) (p steps terms parts fuel : Nat) (G V : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval)
    (hg : BoxOracle (halfKick eps grad) G) (hv : BoxOracle (fullDrift eps (diagonalVelocity m)) V)
    (hh : EnergyOracle (energy model (diagonalVelocity m)) H)
    (q variance out : BoxVec d) (x : Vec d) (hq : boxContains q x) (hvar : boxContains variance (fun i => (m.variance i : ℝ)))
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → Fin n → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (hdraws : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (List.ofFn (rs i)))
    (u : RatInterval) (ur : ℝ) (hu : Contains u.real ur)
    (ho : generatedPositionBox p steps terms parts fuel G V H q variance bs u = some out) :
    boxContains out (cappedPairPosition model grad m eps steps x (rawPairs rs,ur)) := by
  rw [← raw_position_pair_eq model grad m eps steps x rs hr ur]
  exact generated_position_box_sound p steps terms parts fuel _ _ _ G V H hg hv hh q variance out x _ hq hvar bs _ hdraws u ur hu ho

end AxiomInfer.HMC

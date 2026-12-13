import AxiomInferL4Campaign.Interval
import AxiomInfer.MCMC.RMHMC.VectorResidual

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.RMHMC Filter
open scoped Topology BigOperators

theorem residual_radius_tends_zero (x : Nat → ℚ) (a : Nat → RatInterval) (r : ℝ)
    (hx : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 r)) (ha : TighteningScalar a r) :
    Tendsto (fun n => (residualRadius (x n) (a n) : ℝ)) atTop (𝓝 0) := by
  have hl := (hx.sub ha.1).abs
  have hu := (hx.sub ha.2).abs
  simpa [residualRadius] using hl.max hu

/-- Finite dimensional residual bound, including the empty vector. -/
theorem vector_residual_tends_zero (d : Nat) (x : Nat → Fin d → ℚ) (a : Nat → Fin d → RatInterval)
    (r : Fin d → ℝ) (hx : ∀ i, Tendsto (fun n => (x n i : ℝ)) atTop (𝓝 (r i)))
    (ha : ∀ i, TighteningScalar (fun n => a n i) (r i)) :
    Tendsto (fun n => (vectorResidual (x n) (a n) : ℝ)) atTop (𝓝 0) := by
  induction d with
  | zero => simp [vectorResidual]
  | succ d ih =>
    have ht := (residual_radius_tends_zero (fun n => x n 0) (fun n => a n 0) (r 0) (hx 0) (ha 0)).add
      (ih (fun n i => x n i.succ) (fun n i => a n i.succ) (fun i => r i.succ)
        (fun i => hx i.succ) (fun i => ha i.succ))
    simpa [vectorResidual,Fin.sum_univ_succ] using ht

/-- The actual residual certificate tightens as the rational iterate
and its certified map evaluation converge to the same fixed point. -/
theorem vector_root_box_tightening {d : Nat} (x : Nat → Fin d → ℚ) (a : Nat → Fin d → RatInterval)
    (r : Fin d → ℝ) (c : ℚ) (hc : 0 ≤ c ∧ c < 1)
    (hx : ∀ i, Tendsto (fun n => (x n i : ℝ)) atTop (𝓝 (r i)))
    (ha : ∀ i, TighteningScalar (fun n => a n i) (r i)) :
    ∃ b : Nat → Fin d → RatInterval,
      (∀ n, vectorRootBox (x n) c (a n) = some (b n)) ∧ ∀ i, TighteningScalar (fun n => b n i) (r i) := by
  let rad : Nat → ℚ := fun n => vectorResidual (x n) (a n)/(1-c)
  have hn (n : Nat) : 0 ≤ rad n := div_nonneg (vector_residual_nonneg _ _) (sub_nonneg.mpr hc.2.le)
  let b : Nat → Fin d → RatInterval := fun n i => ⟨x n i-rad n,x n i+rad n,by linarith [hn n]⟩
  refine ⟨b,?_,?_⟩
  · intro n
    simp [vectorRootBox,hc,b,rad]
  · have hr : Tendsto (fun n => (rad n : ℝ)) atTop (𝓝 0) := by
      simpa [rad] using (vector_residual_tends_zero d x a r hx ha).div_const (1-(c : ℝ))
    intro i
    exact ⟨by simpa [b] using (hx i).sub hr,by simpa [b] using (hx i).add hr⟩

end AxiomInfer.Campaign

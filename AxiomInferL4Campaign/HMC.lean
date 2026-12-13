import AxiomInferL4Campaign.Interval
import AxiomInfer.MCMC.HMC.IntervalTransition

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Provider AxiomInfer.HMC Filter
open scoped Topology

def TighteningVector {d : Nat} (a : Nat → BoxVec d) (x : RealVec d) : Prop :=
  ∀ i, TighteningScalar (fun n => a n i) (x i)

def TighteningPhase {d : Nat} (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d)) : Prop :=
  TighteningVector (fun n => (a n).1) z.1 ∧ TighteningVector (fun n => (a n).2) z.2

/-- A precision-indexed vector oracle preserves convergence on any
convergent sequence of input boxes. Soundness remains a separate condition. -/
def TighteningOracle {d : Nat} (G : Nat → BoxVec d → BoxVec d) (g : RealVec d → RealVec d) : Prop :=
  ∀ a x, TighteningVector a x → TighteningVector (fun n => G n (a n)) (g x)

theorem box_add_tightening {d : Nat} (a b : Nat → BoxVec d) (x y : RealVec d)
    (ha : TighteningVector a x) (hb : TighteningVector b y) :
    TighteningVector (fun n => boxAdd n (a n) (b n)) (x+y) :=
  fun i => regrid_tightening _ _ (add_tightening _ _ _ _ (ha i) (hb i))

theorem box_scale_tightening {d : Nat} (coeff : Fin d → ℚ) :
    TighteningOracle (fun _ => boxScale coeff) (fun x i => (coeff i : ℝ)*x i) := by
  intro a x h i
  exact gaussian_tightening_mul _ _ _ _ (gaussian_tightening_point (coeff i)) (h i)

theorem box_kick_tightening {d : Nat} (G : Nat → BoxVec d → BoxVec d) (g : RealVec d → RealVec d)
    (hg : TighteningOracle G g) (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d))
    (h : TighteningPhase a z) : TighteningPhase (fun n => boxKick n (G n) (a n)) (kick g z) :=
  ⟨h.1, box_add_tightening _ _ _ _ h.2 (hg _ _ h.1)⟩

theorem box_drift_tightening {d : Nat} (V : Nat → BoxVec d → BoxVec d) (v : RealVec d → RealVec d)
    (hv : TighteningOracle V v) (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d))
    (h : TighteningPhase a z) : TighteningPhase (fun n => boxDrift n (V n) (a n)) (drift v z) :=
  ⟨box_add_tightening _ _ _ _ h.1 (hv _ _ h.2), h.2⟩

theorem box_leapfrog_tightening {d : Nat} (G V : Nat → BoxVec d → BoxVec d) (g v : RealVec d → RealVec d)
    (hg : TighteningOracle G g) (hv : TighteningOracle V v)
    (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d)) (h : TighteningPhase a z) :
    TighteningPhase (fun n => boxLeapfrog n (G n) (V n) (a n)) (leapfrog g v z) :=
  box_kick_tightening G g hg _ _ (box_drift_tightening V v hv _ _ (box_kick_tightening G g hg _ _ h))

theorem box_integrate_tightening {d : Nat} (G V : Nat → BoxVec d → BoxVec d) (g v : RealVec d → RealVec d)
    (hg : TighteningOracle G g) (hv : TighteningOracle V v) (k : Nat)
    (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d)) (h : TighteningPhase a z) :
    TighteningPhase (fun n => boxIntegrate n (G n) (V n) k (a n)) (integrate g v k z) := by
  induction k with
  | zero => exact h
  | succ k ih => exact box_leapfrog_tightening G V g v hg hv _ _ ih

theorem box_flip_tightening {d : Nat} (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d))
    (h : TighteningPhase a z) : TighteningPhase (fun n => boxFlip (a n)) (flip z) :=
  ⟨h.1, fun i => gaussian_tightening_neg _ _ (h.2 i)⟩

/-- The diagonal Gaussian/linear reference trajectory has no remaining
assumption about convergence of its gradient or velocity evaluation. -/
theorem diagonal_linear_trajectory_tightening {d : Nat} (g v : Fin d → ℚ) (k : Nat)
    (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d)) (h : TighteningPhase a z) :
    TighteningPhase (fun n => boxIntegrate n (boxScale g) (boxScale v) k (a n))
      (integrate (fun x i => (g i : ℝ)*x i) (fun x i => (v i : ℝ)*x i) k z) :=
  box_integrate_tightening _ _ _ _ (box_scale_tightening g) (box_scale_tightening v) k a z h

theorem cached_box_integrate_tightening {d : Nat} (G V : Nat → BoxVec d → BoxVec d) (g v : RealVec d → RealVec d)
    (hg : TighteningOracle G g) (hv : TighteningOracle V v) (k : Nat)
    (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d)) (h : TighteningPhase a z) :
    TighteningPhase (fun n => (cachedBoxIntegrate n (G n) (V n) k (initBoxCache (G n) (a n))).state)
      (integrate g v k z) := by
  have he : (fun n => (cachedBoxIntegrate n (G n) (V n) k (initBoxCache (G n) (a n))).state) =
      (fun n => boxIntegrate n (G n) (V n) k (a n)) := by
    funext n
    exact cached_box_integrate_eq n (G n) (V n) k _ rfl
  rw [he]
  exact box_integrate_tightening G V g v hg hv k a z h

/-- The extra integer-grid rounding in the actual MH decision does not
prevent resolution of a strict comparison. -/
theorem grid_mh_eventually (u a b : Nat → RatInterval) (x y z : ℝ)
    (hu : TighteningScalar u x) (ha : TighteningScalar a y) (hb : TighteningScalar b z)
    (hne : x ≠ min 0 (y-z)) :
    ∀ᶠ n in atTop, gridMH ((u n).toGrid n) ((a n).toGrid n) ((b n).toGrid n) ≠ .ambiguous := by
  have conv (c : Nat → RatInterval) (r : ℝ) (h : TighteningScalar c r) :
      Tendsto (fun n => gridValue n ((c n).toGrid n).lo) atTop (𝓝 r) ∧
      Tendsto (fun n => gridValue n ((c n).toGrid n).hi) atTop (𝓝 r) := by
    simpa [TighteningScalar,RatInterval.regrid,GridInterval.toRat,gridValue,gridScale] using regrid_tightening c r h
  have hU := conv u x hu
  have hA := conv a y ha
  have hB := conv b z hb
  have hlo : Tendsto (fun n => min 0 (gridValue n ((a n).toGrid n).lo - gridValue n ((b n).toGrid n).hi)) atTop (𝓝 (min 0 (y-z))) :=
    tendsto_const_nhds.min (hA.1.sub hB.2)
  have hhi : Tendsto (fun n => min 0 (gridValue n ((a n).toGrid n).hi - gridValue n ((b n).toGrid n).lo)) atTop (𝓝 (min 0 (y-z))) :=
    tendsto_const_nhds.min (hA.2.sub hB.1)
  rcases lt_or_gt_of_ne hne with hl | hh
  · filter_upwards [hU.2.eventually_lt hlo hl] with n hn
    have hc : ((u n).toGrid n).hi ≤ min 0 (((a n).toGrid n).lo-((b n).toGrid n).hi) := by
      by_contra! h
      have he := grid_value_strict n h
      rw [grid_value_min_zero,grid_value_sub] at he
      exact (not_lt_of_ge he.le) hn
    simp [gridMH,gridCompare,gridClamp,gridSubtract,hc]
  · filter_upwards [hhi.eventually_lt hU.1 hh] with n hn
    have hc : min 0 (((a n).toGrid n).hi-((b n).toGrid n).lo) < ((u n).toGrid n).lo := by
      by_contra! h
      have he := grid_value_mono n h
      rw [grid_value_min_zero,grid_value_sub] at he
      exact (not_lt_of_ge he) hn
    by_cases hac : ((u n).toGrid n).hi ≤ min 0 (((a n).toGrid n).lo-((b n).toGrid n).hi) <;>
      simp [gridMH,gridCompare,gridClamp,gridSubtract,hac,hc]

/-- The actual finite-trajectory transition eventually decides, under
convergent model gradient, velocity and energy oracles and a strict
comparison on the original acceptance draw. -/
theorem box_transition_eventually {d : Nat} (G V : Nat → BoxVec d → BoxVec d) (g v : RealVec d → RealVec d)
    (H : Nat → Phase (BoxVec d) → RatInterval) (E : Phase (RealVec d) → ℝ)
    (hg : TighteningOracle G g) (hv : TighteningOracle V v)
    (he : ∀ a z, TighteningPhase a z → TighteningScalar (fun n => H n (a n)) (E z))
    (k : Nat) (a : Nat → Phase (BoxVec d)) (z : Phase (RealVec d)) (h : TighteningPhase a z)
    (u : Nat → RatInterval) (r : ℝ) (hu : TighteningScalar u r)
    (hne : r ≠ min 0 (E z - E (flip (integrate g v k z)))) :
    ∀ᶠ n in atTop, (boxTransition n k (G n) (V n) (H n) (a n) (u n)).isSome = true := by
  let candidate : Nat → Phase (BoxVec d) := fun n => boxFlip (boxIntegrate n (G n) (V n) k (a n))
  have hc : TighteningPhase candidate (flip (integrate g v k z)) :=
    box_flip_tightening _ _ (box_integrate_tightening G V g v hg hv k a z h)
  have ht := grid_mh_eventually u (fun n => H n (a n)) (fun n => H n (candidate n)) r (E z)
    (E (flip (integrate g v k z))) hu (he a z h) (he candidate _ hc) hne
  filter_upwards [ht] with n hn
  change (match gridMH ((u n).toGrid n) ((H n (a n)).toGrid n) ((H n (candidate n)).toGrid n) with
    | .accept => some (candidate n) | .reject => some (a n) | .ambiguous => none).isSome = true
  cases hd : gridMH ((u n).toGrid n) ((H n (a n)).toGrid n) ((H n (candidate n)).toGrid n) with
  | accept => rfl
  | reject => rfl
  | ambiguous => exact (hn hd).elim

end AxiomInfer.Campaign

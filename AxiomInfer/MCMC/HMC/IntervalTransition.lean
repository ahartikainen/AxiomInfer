import AxiomInfer.MCMC.HMC.IntervalTrajectory
import AxiomInfer.MCMC.HMC.Cached

set_option autoImplicit false

namespace AxiomInfer.HMC

open AxiomInfer.Numerics

/-- The state enclosure includes both position and momentum. Momentum
flip is part of the mathematical involutive proposal. -/
def boxFlip {d : Nat} (a : Phase (BoxVec d)) : Phase (BoxVec d) :=
  (a.1,fun i => (a.2 i).neg)

theorem box_flip_sound {d : Nat} (a : Phase (BoxVec d)) (z : Phase (RealVec d))
    (h : phaseContains a z) : phaseContains (boxFlip a) (flip z) :=
  ⟨h.1,fun i => rat_neg_sound _ _ (h.2 i)⟩

/-- Energy oracle must enclose the energy of every represented phase point. -/
def EnergyOracle {d : Nat} (h : Phase (RealVec d) → ℝ) (H : Phase (BoxVec d) → RatInterval) : Prop :=
  ∀ a z, phaseContains a z → Contains (H a).real (h z)

/-- Reference decision on one fixed trajectory and ideal log-uniform draw.
A refreshed momentum must be supplied by a separate Gaussian variate law. -/
noncomputable def referenceTransition {d : Nat} (g v : RealVec d → RealVec d)
    (h : Phase (RealVec d) → ℝ) (n : Nat) (z : Phase (RealVec d)) (u : ℝ) : Phase (RealVec d) :=
  let candidate := flip (integrate g v n z)
  if u ≤ min 0 (h z-h candidate) then candidate else z

/-- Executable enclosure of the complete phase-space proposal and MH
branch. Failure is explicit and retains the original logical variate.
A successful output encloses the ideal state; its midpoint is NOT
claimed to have the continuous invariant law. -/
def boxTransition {d : Nat} (p n : Nat) (G V : BoxVec d → BoxVec d)
    (H : Phase (BoxVec d) → RatInterval) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  let candidate := boxFlip (boxIntegrate p G V n a)
  match gridMH (u.toGrid p) ((H a).toGrid p) ((H candidate).toGrid p) with
  | .accept => some candidate
  | .reject => some a
  | .ambiguous => none

theorem box_transition_sound {d : Nat} (p n : Nat) (g v : RealVec d → RealVec d)
    (h : Phase (RealVec d) → ℝ) (G V : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (hh : EnergyOracle h H)
    (a result : Phase (BoxVec d)) (z : Phase (RealVec d)) (u : RatInterval) (ur : ℝ)
    (ha : phaseContains a z) (hu : Contains u.real ur) (hr : boxTransition p n G V H a u = some result) :
    phaseContains result (referenceTransition g v h n z ur) := by
  let candidate := boxFlip (boxIntegrate p G V n a)
  let zr := flip (integrate g v n z)
  have hc : phaseContains candidate zr := box_flip_sound _ _ (box_integrate_sound p g v G V hg hv n a z ha)
  have hU := rat_to_grid_sound p u ur hu
  have hA := rat_to_grid_sound p (H a) (h z) (hh a z ha)
  have hB := rat_to_grid_sound p (H candidate) (h zr) (hh candidate zr hc)
  change (match gridMH (u.toGrid p) ((H a).toGrid p) ((H candidate).toGrid p) with
    | .accept => some candidate | .reject => some a | .ambiguous => none) = some result at hr
  change phaseContains result (if ur ≤ min 0 (h z-h zr) then zr else z)
  cases hd : gridMH (u.toGrid p) ((H a).toGrid p) ((H candidate).toGrid p) with
  | accept =>
    have hp := grid_mh_accept_sound p _ _ _ _ _ _ hU hA hB hd
    simp only [hd,Option.some.injEq] at hr
    rw [← hr,if_pos hp]
    exact hc
  | reject =>
    have hp := grid_mh_reject_sound p _ _ _ _ _ _ hU hA hB hd
    simp only [hd,Option.some.injEq] at hr
    rw [← hr,if_neg (not_le_of_gt hp)]
    exact ha
  | ambiguous => simp [hd] at hr

/-- Reuse the identical interval half-kick at a fixed precision. A cache
validity proof is equality of enclosures, not approximate equality. -/
structure BoxCache (d : Nat) where
  state : Phase (BoxVec d)
  halfKick : BoxVec d
  calls : Nat

def boxCacheValid {d : Nat} (G : BoxVec d → BoxVec d) (s : BoxCache d) : Prop :=
  s.halfKick = G s.state.1

def initBoxCache {d : Nat} (G : BoxVec d → BoxVec d) (a : Phase (BoxVec d)) : BoxCache d :=
  ⟨a,G a.1,1⟩

def cachedBoxStep {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (s : BoxCache d) : BoxCache d :=
  let ph := boxAdd p s.state.2 s.halfKick
  let q := boxAdd p s.state.1 (V ph)
  let k := G q
  ⟨(q,boxAdd p ph k),k,s.calls+1⟩

theorem cached_box_valid {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (s : BoxCache d) :
    boxCacheValid G (cachedBoxStep p G V s) := rfl

theorem cached_box_step_eq {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (s : BoxCache d)
    (hs : boxCacheValid G s) : (cachedBoxStep p G V s).state = boxLeapfrog p G V s.state := by
  have hk : s.halfKick = G s.state.1 := hs
  simp [cachedBoxStep,boxLeapfrog,boxKick,boxDrift,hk]

def cachedBoxIntegrate {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) : Nat → BoxCache d → BoxCache d
  | 0,s => s
  | n+1,s => cachedBoxStep p G V (cachedBoxIntegrate p G V n s)

theorem cached_box_integrate_valid {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (n : Nat) (s : BoxCache d)
    (hs : boxCacheValid G s) : boxCacheValid G (cachedBoxIntegrate p G V n s) := by
  cases n with
  | zero => exact hs
  | succ n => exact cached_box_valid p G V _

theorem cached_box_integrate_eq {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (n : Nat) (s : BoxCache d)
    (hs : boxCacheValid G s) : (cachedBoxIntegrate p G V n s).state = boxIntegrate p G V n s.state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cachedBoxIntegrate,cached_box_step_eq p G V _ (cached_box_integrate_valid p G V n s hs),ih,boxIntegrate]

theorem cached_box_integrate_sound {d : Nat} (p n : Nat) (g v : RealVec d → RealVec d) (G V : BoxVec d → BoxVec d)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (a : Phase (BoxVec d)) (z : Phase (RealVec d)) (ha : phaseContains a z) :
    phaseContains (cachedBoxIntegrate p G V n (initBoxCache G a)).state (integrate g v n z) := by
  rw [cached_box_integrate_eq p G V n _ (by rfl)]
  exact box_integrate_sound p g v G V hg hv n a z ha

theorem cached_box_count {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (n : Nat) (s : BoxCache d) :
    (cachedBoxIntegrate p G V n s).calls = s.calls+n := by
  induction n with
  | zero => simp [cachedBoxIntegrate]
  | succ n ih => simp only [cachedBoxIntegrate,cachedBoxStep,ih,Nat.add_assoc]

end AxiomInfer.HMC

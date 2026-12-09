import AxiomInfer.MCMC.HMC.QuadraticTransition
import Mathlib.Data.List.Forall2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AxiomInfer.HMC

open AxiomInfer.Numerics

/-- The caller supplies enclosures of the original ideal momentum and
uniform draws, not freshly generated replacements on a failed attempt. -/
structure BoxDraw (d : Nat) where
  momentum : BoxVec d
  uniform : RatInterval

structure IdealDraw (d : Nat) where
  momentum : RealVec d
  uniform : ℝ

def DrawContains {d : Nat} (b : BoxDraw d) (r : IdealDraw d) : Prop :=
  boxContains b.momentum r.momentum ∧ Contains b.uniform.real r.uniform

noncomputable def referencePosition {d : Nat} (c : QuadraticConfig d) (n : Nat)
    (q : RealVec d) (r : IdealDraw d) : RealVec d :=
  (quadraticReference c n (q,r.momentum) r.uniform).1

def boxPosition {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (q : BoxVec d) (r : BoxDraw d) : Option (BoxVec d) :=
  (quadraticBoxStep c p n terms parts fuel (q,r.momentum) r.uniform).map Prod.fst

theorem box_position_sound {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (q out : BoxVec d) (x : RealVec d) (b : BoxDraw d) (r : IdealDraw d)
    (hq : boxContains q x) (hr : DrawContains b r)
    (h : boxPosition c p n terms parts fuel q b = some out) :
    boxContains out (referencePosition c n x r) := by
  unfold boxPosition at h
  cases hs : quadraticBoxStep c p n terms parts fuel (q,b.momentum) b.uniform with
  | none => simp [hs] at h
  | some z =>
    simp [hs] at h
    rw [← h]
    have hphase : phaseContains (q,b.momentum) (x,r.momentum) := ⟨hq,hr.1⟩
    have hz := quadratic_box_step_sound c p n terms parts fuel (q,b.momentum) z (x,r.momentum) b.uniform r.uniform
      hphase hr.2 hs
    exact hz.1

/-- Continue with the entire enclosure, NOT its rounded midpoint. This
preserves the original ideal reference path across refreshes and discrete
acceptance decisions. Unresolved stages fail the run explicitly. -/
def boxPositionRun {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat) :
    List (BoxDraw d) → BoxVec d → Option (BoxVec d)
  | [], q => some q
  | b::bs, q => (boxPosition c p n terms parts fuel q b).bind (boxPositionRun c p n terms parts fuel bs)

noncomputable def referencePositionRun {d : Nat} (c : QuadraticConfig d) (n : Nat) :
    List (IdealDraw d) → RealVec d → RealVec d
  | [], q => q
  | r::rs, q => referencePositionRun c n rs (referencePosition c n q r)

theorem box_position_run_sound {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (bs : List (BoxDraw d)) (rs : List (IdealDraw d)) (q out : BoxVec d) (x : RealVec d)
    (hq : boxContains q x) (hr : List.Forall₂ DrawContains bs rs)
    (h : boxPositionRun c p n terms parts fuel bs q = some out) :
    boxContains out (referencePositionRun c n rs x) := by
  induction hr generalizing q x out with
  | nil =>
    simp [boxPositionRun] at h
    subst out
    exact hq
  | cons hbr hrest ih =>
    rw [boxPositionRun] at h
    rename_i b r bs rs
    cases hs : boxPosition c p n terms parts fuel q b with
    | none => simp [hs] at h
    | some next =>
      have hn : boxPositionRun c p n terms parts fuel bs next = some out := by simpa [hs] using h
      exact ih next out (referencePosition c n x r) (box_position_sound c p n terms parts fuel q next x b r hq hbr hs) hn

/-- A bounded final point readout does not feed back into the reference
chain; it is a certified observation of the ideal path. -/
def positionReadout {d : Nat} (q : BoxVec d) (tol : ℚ) : Option (Fin d → ℚ) :=
  if h : ∀ i, (midpointIf (q i) tol).isSome then some (fun i => (midpointIf (q i) tol).get (h i)) else none

theorem position_readout_sound {d : Nat} (q : BoxVec d) (x : RealVec d) (tol : ℚ)
    (out : Fin d → ℚ) (hq : boxContains q x) (h : positionReadout q tol = some out) :
    ∀ i, |(out i : ℝ)-x i| ≤ (tol : ℝ) := by
  unfold positionReadout at h
  split at h
  next hs =>
    rw [← Option.some.inj h]
    intro i
    exact midpoint_if_error _ _ _ _ (hq i) (Option.some_get (hs i)).symm
  next => contradiction

def quadraticRunReadout {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (bs : List (BoxDraw d)) (q : BoxVec d) (tol : ℚ) : Option (Fin d → ℚ) :=
  (boxPositionRun c p n terms parts fuel bs q).bind (fun out => positionReadout out tol)

theorem quadratic_run_readout_error {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (bs : List (BoxDraw d)) (rs : List (IdealDraw d)) (q : BoxVec d) (x : RealVec d)
    (tol : ℚ) (out : Fin d → ℚ) (hq : boxContains q x) (hr : List.Forall₂ DrawContains bs rs)
    (h : quadraticRunReadout c p n terms parts fuel bs q tol = some out) :
    ∀ i, |(out i : ℝ)-(referencePositionRun c n rs x) i| ≤ (tol : ℝ) := by
  unfold quadraticRunReadout at h
  cases hs : boxPositionRun c p n terms parts fuel bs q with
  | none => simp [hs] at h
  | some b =>
    exact position_readout_sound b _ tol out (box_position_run_sound c p n terms parts fuel bs rs q b x hq hr hs)
      (by simpa [hs] using h)

end AxiomInfer.HMC

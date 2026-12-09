import AxiomInfer.MCMC.HMC.IntervalTransition
import AxiomInfer.Numerics.ElementaryInterval
import AxiomInfer.Numerics.VectorInterval
import AxiomInfer.MCMC.HMC.Specification

set_option autoImplicit false
namespace AxiomInfer.HMC

open AxiomInfer.Numerics

/-- Diagonal Gaussian target with rational coefficients. Constant terms
cancel in the acceptance ratio. This is the first completely discharged
energy/gradient enclosure model, not an arbitrary AxiomAD model. -/
structure QuadraticConfig (d : Nat) where
  targetPrecision : Fin d → ℚ
  inverseMass : Fin d → ℚ
  stepSize : ℚ
  targetPositive : ∀ i, 0 < targetPrecision i
  massPositive : ∀ i, 0 < inverseMass i

noncomputable def quadraticEnergy {d : Nat} (c : QuadraticConfig d) (z : Phase (RealVec d)) : ℝ :=
  ((∑ i, z.1 i * ((c.targetPrecision i : ℝ)*z.1 i)) +
    ∑ i, z.2 i * ((c.inverseMass i : ℝ)*z.2 i))/2

def boxQuadraticEnergy {d : Nat} (p : Nat) (c : QuadraticConfig d) (a : Phase (BoxVec d)) : RatInterval :=
  ((RatInterval.point (1/2)).mul
    ((vectorDot p a.1 (boxScale c.targetPrecision a.1)).add
      (vectorDot p a.2 (boxScale c.inverseMass a.2)))).regrid p

theorem quadratic_energy_oracle {d : Nat} (p : Nat) (c : QuadraticConfig d) :
    EnergyOracle (quadraticEnergy c) (boxQuadraticEnergy p c) := by
  intro a z hz
  have hq := vector_dot_sound p a.1 (boxScale c.targetPrecision a.1) z.1
    (fun i => (c.targetPrecision i : ℝ)*z.1 i) hz.1 (box_scale_sound c.targetPrecision _ _ hz.1)
  have hp := vector_dot_sound p a.2 (boxScale c.inverseMass a.2) z.2
    (fun i => (c.inverseMass i : ℝ)*z.2 i) hz.2 (box_scale_sound c.inverseMass _ _ hz.2)
  have h := rat_regrid_sound p _ _ (rat_mul_sound (RatInterval.point (1/2)) _ _ _
    (rat_point_sound (1/2)) (rat_add_sound _ _ _ _ hq hp))
  push_cast at h
  have he : (1/2 : ℝ)*((∑ i, z.1 i*((c.targetPrecision i : ℝ)*z.1 i)) +
      ∑ i, z.2 i*((c.inverseMass i : ℝ)*z.2 i)) = quadraticEnergy c z := by
    unfold quadraticEnergy; ring
  rwa [he] at h

def quadraticKickCoeff {d : Nat} (c : QuadraticConfig d) (i : Fin d) : ℚ :=
  -(c.stepSize/2)*c.targetPrecision i

def quadraticDriftCoeff {d : Nat} (c : QuadraticConfig d) (i : Fin d) : ℚ :=
  c.stepSize*c.inverseMass i

/-- Complete ideal phase update at fixed original momentum and acceptance
uniform. Its continuous draw law is not supplied by a finite rational. -/
noncomputable def quadraticReference {d : Nat} (c : QuadraticConfig d) (n : Nat)
    (z : Phase (RealVec d)) (u : ℝ) : Phase (RealVec d) :=
  referenceTransition (fun x i => (quadraticKickCoeff c i : ℝ)*x i)
    (fun x i => (quadraticDriftCoeff c i : ℝ)*x i) (quadraticEnergy c) n z (Real.log u)

/-- A numerical update for a uniform known through a rational enclosure.
The enclosure can come from an ideal bit stream; no discretized uniform
is asserted to be exactly continuous. On failure refine the same draw. -/
def quadraticBoxStep {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) := do
  let logU ← logInterval u terms parts fuel
  boxTransition p n (boxScale (quadraticKickCoeff c)) (boxScale (quadraticDriftCoeff c))
    (boxQuadraticEnergy p c) a logU

theorem quadratic_box_step_sound {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (a out : Phase (BoxVec d)) (z : Phase (RealVec d)) (u : RatInterval) (ur : ℝ)
    (hz : phaseContains a z) (hu : Contains u.real ur)
    (h : quadraticBoxStep c p n terms parts fuel a u = some out) :
    phaseContains out (quadraticReference c n z ur) := by
  unfold quadraticBoxStep at h
  cases hl : logInterval u terms parts fuel with
  | none => simp [hl] at h
  | some logU =>
    simp [hl] at h
    exact box_transition_sound p n _ _ _ _ _ _ (box_scale_sound _) (box_scale_sound _)
      (quadratic_energy_oracle p c) a out z logU (Real.log ur) hz
      (log_interval_sound u logU terms parts fuel ur hu hl) h

/-- A returned finite point is accompanied by a coordinatewise absolute
error certificate; this is a coupling error for one transition, NOT an
exact invariant continuous distribution for rounded points. -/
def phaseMidpoint {d : Nat} (tol : ℚ) (a : Phase (BoxVec d)) : Option (Phase (Fin d → ℚ)) :=
  if h : (∀ i, (midpointIf (a.1 i) tol).isSome) ∧ (∀ i, (midpointIf (a.2 i) tol).isSome) then
    some (fun i => (midpointIf (a.1 i) tol).get (h.1 i),fun i => (midpointIf (a.2 i) tol).get (h.2 i))
  else none

theorem phase_midpoint_error {d : Nat} (tol : ℚ) (a : Phase (BoxVec d)) (z : Phase (RealVec d))
    (out : Phase (Fin d → ℚ)) (hz : phaseContains a z) (h : phaseMidpoint tol a = some out) :
    (∀ i, |(out.1 i : ℝ)-z.1 i| ≤ (tol : ℝ)) ∧ (∀ i, |(out.2 i : ℝ)-z.2 i| ≤ (tol : ℝ)) := by
  unfold phaseMidpoint at h
  split at h
  next hs =>
    rw [← Option.some.inj h]
    exact ⟨fun i => midpoint_if_error _ _ _ _ (hz.1 i) (Option.some_get (hs.1 i)).symm,
      fun i => midpoint_if_error _ _ _ _ (hz.2 i) (Option.some_get (hs.2 i)).symm⟩
  next => contradiction

def quadraticPointStep {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (tol : ℚ) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (Fin d → ℚ)) :=
  (quadraticBoxStep c p n terms parts fuel a u).bind (phaseMidpoint tol)

theorem quadratic_point_step_error {d : Nat} (c : QuadraticConfig d) (p n terms parts fuel : Nat)
    (tol : ℚ) (a : Phase (BoxVec d)) (z : Phase (RealVec d)) (u : RatInterval) (ur : ℝ)
    (out : Phase (Fin d → ℚ)) (hz : phaseContains a z) (hu : Contains u.real ur)
    (h : quadraticPointStep c p n terms parts fuel tol a u = some out) :
    let ref := quadraticReference c n z ur
    (∀ i, |(out.1 i : ℝ)-ref.1 i| ≤ (tol : ℝ)) ∧ (∀ i, |(out.2 i : ℝ)-ref.2 i| ≤ (tol : ℝ)) := by
  unfold quadraticPointStep at h
  cases he : quadraticBoxStep c p n terms parts fuel a u with
  | none => simp [he] at h
  | some b =>
    have hb : phaseMidpoint tol b = some out := by simpa [he] using h
    exact phase_midpoint_error tol b _ out (quadratic_box_step_sound c p n terms parts fuel a b z u ur hz hu he) hb

end AxiomInfer.HMC

import AxiomInfer.Numerics.RationalInterval
import AxiomInfer.MCMC.HMC.Leapfrog

set_option autoImplicit false

namespace AxiomInfer.HMC

open AxiomInfer.Numerics

abbrev BoxVec (d : Nat) := Fin d → RatInterval
abbrev RealVec (d : Nat) := Fin d → ℝ

def boxContains {d : Nat} (a : BoxVec d) (x : RealVec d) : Prop :=
  ∀ i, Contains (a i).real (x i)

def phaseContains {d : Nat} (a : Phase (BoxVec d)) (z : Phase (RealVec d)) : Prop :=
  boxContains a.1 z.1 ∧ boxContains a.2 z.2

def boxPoint {d : Nat} (x : Fin d → ℚ) : BoxVec d := fun i => RatInterval.point (x i)

theorem box_point_sound {d : Nat} (x : Fin d → ℚ) : boxContains (boxPoint x) (fun i => (x i : ℝ)) :=
  fun i => rat_point_sound (x i)

/-- Rounding after each vector addition prevents unbounded denominator growth.
Precision is an absolute binary grid budget, not an IEEE significand width. -/
def boxAdd {d : Nat} (p : Nat) (a b : BoxVec d) : BoxVec d :=
  fun i => ((a i).add (b i)).regrid p

theorem box_add_sound {d : Nat} (p : Nat) (a b : BoxVec d) (x y : RealVec d)
    (hx : boxContains a x) (hy : boxContains b y) : boxContains (boxAdd p a b) (x+y) :=
  fun i => rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ (hx i) (hy i))

/-- Numerical AD oracles must enclose all real evaluations of an input box.
The contract is intentionally stronger than pointwise derivative accuracy. -/
def BoxOracle {d : Nat} (g : RealVec d → RealVec d) (G : BoxVec d → BoxVec d) : Prop :=
  ∀ a x, boxContains a x → boxContains (G a) (g x)

def boxKick {d : Nat} (p : Nat) (G : BoxVec d → BoxVec d) (a : Phase (BoxVec d)) : Phase (BoxVec d) :=
  (a.1, boxAdd p a.2 (G a.1))

def boxDrift {d : Nat} (p : Nat) (V : BoxVec d → BoxVec d) (a : Phase (BoxVec d)) : Phase (BoxVec d) :=
  (boxAdd p a.1 (V a.2), a.2)

theorem box_kick_sound {d : Nat} (p : Nat) (g : RealVec d → RealVec d) (G : BoxVec d → BoxVec d)
    (hg : BoxOracle g G) (a : Phase (BoxVec d)) (z : Phase (RealVec d)) (h : phaseContains a z) :
    phaseContains (boxKick p G a) (kick g z) :=
  ⟨h.1, box_add_sound p _ _ _ _ h.2 (hg _ _ h.1)⟩

theorem box_drift_sound {d : Nat} (p : Nat) (v : RealVec d → RealVec d) (V : BoxVec d → BoxVec d)
    (hv : BoxOracle v V) (a : Phase (BoxVec d)) (z : Phase (RealVec d)) (h : phaseContains a z) :
    phaseContains (boxDrift p V a) (drift v z) :=
  ⟨box_add_sound p _ _ _ _ h.1 (hv _ _ h.2), h.2⟩

def boxLeapfrog {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) (a : Phase (BoxVec d)) : Phase (BoxVec d) :=
  boxKick p G (boxDrift p V (boxKick p G a))

theorem box_leapfrog_sound {d : Nat} (p : Nat) (g v : RealVec d → RealVec d) (G V : BoxVec d → BoxVec d)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (a : Phase (BoxVec d)) (z : Phase (RealVec d))
    (h : phaseContains a z) : phaseContains (boxLeapfrog p G V a) (leapfrog g v z) :=
  box_kick_sound p g G hg _ _ (box_drift_sound p v V hv _ _ (box_kick_sound p g G hg _ _ h))

def boxIntegrate {d : Nat} (p : Nat) (G V : BoxVec d → BoxVec d) : Nat → Phase (BoxVec d) → Phase (BoxVec d)
  | 0, a => a
  | n+1, a => boxLeapfrog p G V (boxIntegrate p G V n a)

theorem box_integrate_sound {d : Nat} (p : Nat) (g v : RealVec d → RealVec d) (G V : BoxVec d → BoxVec d)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (n : Nat) (a : Phase (BoxVec d)) (z : Phase (RealVec d))
    (h : phaseContains a z) : phaseContains (boxIntegrate p G V n a) (integrate g v n z) := by
  induction n with
  | zero => exact h
  | succ n ih => exact box_leapfrog_sound p g v G V hg hv _ _ ih

/-- Fully executable and discharged box oracle for diagonal linear maps.
Includes Gaussian target half-kicks and diagonal mass inverse drifts. -/
def boxScale {d : Nat} (coeff : Fin d → ℚ) (a : BoxVec d) : BoxVec d :=
  fun i => (RatInterval.point (coeff i)).mul (a i)

theorem box_scale_sound {d : Nat} (coeff : Fin d → ℚ) :
    BoxOracle (fun x i => (coeff i : ℝ) * x i) (boxScale coeff) := by
  intro a x h i
  exact rat_mul_sound _ _ _ _ (rat_point_sound (coeff i)) (h i)

theorem diagonal_linear_trajectory_sound {d : Nat} (p n : Nat) (g v : Fin d → ℚ)
    (a : Phase (BoxVec d)) (z : Phase (RealVec d)) (h : phaseContains a z) :
    phaseContains (boxIntegrate p (boxScale g) (boxScale v) n a)
      (integrate (fun x i => (g i : ℝ) * x i) (fun x i => (v i : ℝ) * x i) n z) :=
  box_integrate_sound p _ _ _ _ (box_scale_sound g) (box_scale_sound v) n a z h

end AxiomInfer.HMC

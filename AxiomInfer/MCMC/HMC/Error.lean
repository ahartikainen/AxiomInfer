import AxiomInfer.MCMC.HMC.Specification
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open scoped NNReal

namespace AxiomInfer.HMC

/-- A phase-space kick has Lipschitz factor at most 1+Lg under the
maximum product metric. This is a conservative global bound. -/
theorem kick_lipschitz {V : Type*} [NormedAddCommGroup V] (g : V → V)
    (L : ℝ≥0) (hg : LipschitzWith L g) : LipschitzWith (1+L) (kick g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hq : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hp : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hg' := hg.dist_le_mul_of_le hq
  have hsum := dist_add_add_le x.2 (g x.1) y.2 (g y.1)
  change max (dist x.1 y.1) (dist (x.2+g x.1) (y.2+g y.1)) ≤ ((1+L : ℝ≥0) : ℝ) * dist x y
  simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  apply max_le
  · linarith [mul_nonneg L.coe_nonneg (dist_nonneg : 0 ≤ dist x y)]
  · linarith

theorem drift_lipschitz {V : Type*} [NormedAddCommGroup V] (v : V → V)
    (L : ℝ≥0) (hv : LipschitzWith L v) : LipschitzWith (1+L) (drift v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hq : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hp : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hv' := hv.dist_le_mul_of_le hp
  have hsum := dist_add_add_le x.1 (v x.2) y.1 (v y.2)
  change max (dist (x.1+v x.2) (y.1+v y.2)) (dist x.2 y.2) ≤ ((1+L : ℝ≥0) : ℝ) * dist x y
  simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  apply max_le
  · linarith
  · linarith [mul_nonneg L.coe_nonneg (dist_nonneg : 0 ≤ dist x y)]

theorem leapfrog_lipschitz {V : Type*} [NormedAddCommGroup V] (g v : V → V)
    (Lg Lv : ℝ≥0) (hg : LipschitzWith Lg g) (hv : LipschitzWith Lv v) :
    LipschitzWith ((1+Lg)*((1+Lv)*(1+Lg))) (leapfrog g v) :=
  (kick_lipschitz g Lg hg).comp ((drift_lipschitz v Lv hv).comp (kick_lipschitz g Lg hg))

/-- Uniform local defect model for a numerical shear. This bound must be
supplied by the actual AD and floating-point backend, not assumed silently. -/
theorem leapfrog_local_defect {V : Type*} [NormedAddCommGroup V] (g v : V → V)
    (numKick numDrift : Phase V → Phase V) (Lg Lv : ℝ≥0)
    (hg : LipschitzWith Lg g) (hv : LipschitzWith Lv v)
    (ek ed : ℝ) (hk : ∀ z, dist (numKick z) (kick g z) ≤ ek)
    (hd : ∀ z, dist (numDrift z) (drift v z) ≤ ed) (z : Phase V) :
    dist (numKick (numDrift (numKick z))) (leapfrog g v z) ≤
      ek + (1+(Lg : ℝ)) * (ed + (1+(Lv : ℝ))*ek) := by
  have h₁ := (drift_lipschitz v Lv hv).dist_le_mul_of_le (hk z)
  have h₂ : dist (numDrift (numKick z)) (drift v (kick g z)) ≤ ed + (1+(Lv : ℝ))*ek := by
    have ht := dist_triangle (numDrift (numKick z)) (drift v (numKick z)) (drift v (kick g z))
    have he := hd (numKick z)
    simp only [NNReal.coe_add, NNReal.coe_one] at h₁
    linarith
  have h₃ := (kick_lipschitz g Lg hg).dist_le_mul_of_le h₂
  have h₄ := hk (numDrift (numKick z))
  have ht := dist_triangle (numKick (numDrift (numKick z))) (kick g (numDrift (numKick z)))
      (kick g (drift v (kick g z)))
  simp only [NNReal.coe_add, NNReal.coe_one] at h₃
  change dist (numKick (numDrift (numKick z))) (kick g (drift v (kick g z))) ≤ _
  linarith

noncomputable def trajectoryError (L delta initial : ℝ) : Nat → ℝ
  | 0 => initial
  | n+1 => delta + L * trajectoryError L delta initial n

def numericalTrajectory {S : Type*} (step : S → S) : Nat → S → S
  | 0, z => z
  | n+1, z => step (numericalTrajectory step n z)

/-- Accumulated trajectory error for arbitrary approximate implementation
of the exact leapfrog with a certified uniform local defect. No claim of
volume preservation or detailed balance for the approximate map follows. -/
theorem trajectory_defect {V : Type*} [NormedAddCommGroup V] (g v : V → V)
    (numStep : Phase V → Phase V) (L : ℝ≥0) (hL : LipschitzWith L (leapfrog g v))
    (delta initial : ℝ) (hlocal : ∀ z, dist (numStep z) (leapfrog g v z) ≤ delta)
    (x y : Phase V) (hinit : dist x y ≤ initial) (n : Nat) :
    dist (numericalTrajectory numStep n x) (integrate g v n y) ≤ trajectoryError L delta initial n := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    let a := numericalTrajectory numStep n x
    let b := integrate g v n y
    have ht := dist_triangle (numStep a) (leapfrog g v a) (leapfrog g v b)
    have h₁ := hlocal a
    have h₂ := hL.dist_le_mul_of_le ih
    change dist (numStep a) (leapfrog g v b) ≤ delta + (L : ℝ)*trajectoryError L delta initial n
    linarith

/-- If the energy map is Lipschitz on the certified region, propagate
state error into the acceptance-energy error budget. -/
theorem energy_error_from_state {S : Type*} [MetricSpace S] (E : S → ℝ)
    (L : ℝ≥0) (hL : LipschitzWith L E) (x y : S) (e : ℝ) (he : dist x y ≤ e) :
    |E x - E y| ≤ (L : ℝ)*e := by
  simpa only [Real.dist_eq] using hL.dist_le_mul_of_le he

end AxiomInfer.HMC

import AxiomInfer.Optimization.TrustRegion
import Mathlib.Data.Rat.BigOperators

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics
open scoped BigOperators

def dotQ {d : Nat} (a b : QPoint d) : ℚ := ∑ i,a i*b i

def hvpQ {d : Nat} (H : Fin d → Fin d → ℚ) (a : QPoint d) : QPoint d :=
  fun i => ∑ j,H i j*a j

def qscale {d : Nat} (a : ℚ) (x : QPoint d) : QPoint d := fun i => a*x i

def qadd {d : Nat} (x y : QPoint d) : QPoint d := fun i => x i+y i

def qneg {d : Nat} (x : QPoint d) : QPoint d := qscale (-1) x

def quadraticModel {d : Nat} (g : QPoint d) (H : QPoint d → QPoint d) (s : QPoint d) : ℚ :=
  dotQ g s + dotQ s (H s)/2

theorem dot_q_self {d : Nat} (a : QPoint d) : dotQ a a = squaredNormQ a := by
  simp [dotQ,squaredNormQ,pow_two]

theorem dot_q_self_nonneg {d : Nat} (a : QPoint d) : 0 ≤ dotQ a a := by
  rw [dot_q_self]; exact squared_norm_nonneg _

theorem dot_q_add_right {d : Nat} (a b c : QPoint d) : dotQ a (qadd b c) = dotQ a b + dotQ a c := by
  simp [dotQ,qadd,mul_add,Finset.sum_add_distrib]

theorem dot_q_scale_right {d : Nat} (a b : QPoint d) (t : ℚ) : dotQ a (qscale t b) = t*dotQ a b := by
  unfold dotQ qscale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem dot_q_comm {d : Nat} (a b : QPoint d) : dotQ a b = dotQ b a := by
  unfold dotQ
  apply Finset.sum_congr rfl
  intro i _; ring

theorem hvp_q_add {d : Nat} (H : Fin d → Fin d → ℚ) (a b : QPoint d) : hvpQ H (qadd a b) = qadd (hvpQ H a) (hvpQ H b) := by
  funext i; simp [hvpQ,qadd,mul_add,Finset.sum_add_distrib]

theorem hvp_q_scale {d : Nat} (H : Fin d → Fin d → ℚ) (t : ℚ) (a : QPoint d) : hvpQ H (qscale t a) = qscale t (hvpQ H a) := by
  funext i
  unfold hvpQ qscale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring

theorem hvp_q_symmetric {d : Nat} (H : Fin d → Fin d → ℚ) (h : ∀ i j,H i j = H j i) (x y : QPoint d) :
    dotQ x (hvpQ H y) = dotQ y (hvpQ H x) := by
  unfold dotQ hvpQ
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h j i]; ring

/-- The actual quadratic model along the CG direction. -/
theorem quadratic_ray_exact {d : Nat} (g s v : QPoint d) (H : Fin d → Fin d → ℚ) (h : ∀ i j,H i j = H j i) (t : ℚ) :
    quadraticModel g (hvpQ H) (qadd s (qscale t v)) =
      quadraticModel g (hvpQ H) s+t*dotQ (qadd g (hvpQ H s)) v+t^2*dotQ v (hvpQ H v)/2 := by
  simp only [quadraticModel,hvp_q_add,hvp_q_scale,dot_q_add_right,dot_q_scale_right]
  rw [dot_q_comm (qadd s (qscale t v)) (hvpQ H s),dot_q_add_right,dot_q_scale_right]
  rw [dot_q_comm (qadd s (qscale t v)) (hvpQ H v),dot_q_add_right,dot_q_scale_right]
  rw [dot_q_comm (qadd g (hvpQ H s)) v,dot_q_add_right]
  rw [hvp_q_symmetric H h v s, dot_q_comm (hvpQ H s) s, dot_q_comm (hvpQ H v) v, dot_q_comm v g]
  rw [dot_q_comm (hvpQ H s) v, hvp_q_symmetric H h v s, dot_q_comm (hvpQ H v) s]
  ring

/-- Bisection keeps a feasible lower endpoint. It never rounds an
inexact boundary intersection outside the trust region. -/
def feasibleRay {d : Nat} (radius : ℚ) (s v : QPoint d) : Nat → ℚ → ℚ → ℚ
  | 0,lo,_ => lo
  | n+1,lo,hi =>
    let mid := (lo+hi)/2
    if squaredNormQ (move s v mid) ≤ radius^2 then feasibleRay radius s v n mid hi
    else feasibleRay radius s v n lo mid

theorem feasible_ray_bounds {d : Nat} (radius : ℚ) (s v : QPoint d) (n : Nat) (lo hi : ℚ)
    (hl : lo ≤ hi) (hf : squaredNormQ (move s v lo) ≤ radius^2) :
    lo ≤ feasibleRay radius s v n lo hi ∧ feasibleRay radius s v n lo hi ≤ hi ∧
      squaredNormQ (move s v (feasibleRay radius s v n lo hi)) ≤ radius^2 := by
  induction n generalizing lo hi with
  | zero => exact ⟨le_rfl,hl,hf⟩
  | succ n ih =>
    simp only [feasibleRay]
    split
    · have h := ih ((lo+hi)/2) hi (by linarith) ‹_›
      exact ⟨(show lo ≤ (lo+hi)/2 by linarith).trans h.1,h.2⟩
    · have h := ih lo ((lo+hi)/2) (by linarith) hf
      exact ⟨h.1,h.2.1.trans (by linarith),h.2.2⟩

/-- A rational upper bound beyond the boundary whenever v is nonzero.
No division by a zero component is used (the zero component contributes 0). -/
def boundaryCap {d : Nat} (radius : ℚ) (v : QPoint d) : ℚ :=
  1+2*radius*(∑ i, if v i = 0 then 0 else |v i|⁻¹)

theorem boundary_cap_positive {d : Nat} (radius : ℚ) (v : QPoint d) (h : 0 ≤ radius) : 0 < boundaryCap radius v := by
  have hs : 0 ≤ ∑ i, if v i = 0 then (0 : ℚ) else |v i|⁻¹ := by
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  unfold boundaryCap
  positivity

structure CGState (d : Nat) where
  step : QPoint d
  residual : QPoint d
  direction : QPoint d

def cgInit {d : Nat} (g : QPoint d) : CGState d := ⟨fun _ => 0,g,qneg g⟩

inductive CGResult (d : Nat) where
  | progress : CGState d → CGResult d
  | converged : CGState d → CGResult d
  | boundary : CGState d → CGResult d
  | negativeCurvature : CGState d → CGResult d
  | unresolved : CGState d → CGResult d

def CGResult.state {d : Nat} : CGResult d → CGState d
  | .progress s | .converged s | .boundary s | .negativeCurvature s | .unresolved s => s

structure CGTrial (d : Nat) where
  next : CGState d
  negative : Bool
  boundary : Bool

/-- The trial builder implements the truncated conjugate-gradient direction
recurrence. It uses only an HVP callback, never a dense Hessian allocation. -/
def makeCGTrial {d : Nat} (radius : ℚ) (bits : Nat) (g : QPoint d) (H : QPoint d → QPoint d)
    (s : CGState d) : CGTrial d :=
  let r := qadd g (H s.step)
  let rr := dotQ r r
  let slope := dotQ r s.direction
  let curvature := dotQ s.direction (H s.direction)
  let negative : Bool := decide (curvature ≤ 0)
  let cap := if negative then boundaryCap radius s.direction else -slope/curvature
  let boundary : Bool := negative || decide (radius^2 < squaredNormQ (move s.step s.direction cap))
  let t := if boundary then feasibleRay radius s.step s.direction bits 0 cap else cap
  let next := move s.step s.direction t
  let r' := qadd g (H next)
  let beta := dotQ r' r'/rr
  ⟨⟨next,r',qadd (qneg r') (qscale beta s.direction)⟩,negative,boundary⟩

/-- The trial is used only if feasible and strictly decreasing the actual
rational quadratic model. Negative curvature and boundary exits are
separate from residual convergence. -/
def finishCGTrial {d : Nat} (radius : ℚ) (g : QPoint d) (H : QPoint d → QPoint d)
    (s : CGState d) (trial : CGTrial d) : CGResult d :=
  if squaredNormQ trial.next.step ≤ radius^2 ∧ quadraticModel g H trial.next.step < quadraticModel g H s.step then
    if trial.negative then .negativeCurvature trial.next else if trial.boundary then .boundary trial.next else .progress trial.next
  else .unresolved s

theorem finish_cg_trial_safe {d : Nat} (radius : ℚ) (g : QPoint d) (H : QPoint d → QPoint d)
    (s : CGState d) (trial : CGTrial d) (hs : squaredNormQ s.step ≤ radius^2) :
    let out := (finishCGTrial radius g H s trial).state.step
    squaredNormQ out ≤ radius^2 ∧ quadraticModel g H out ≤ quadraticModel g H s.step := by
  unfold finishCGTrial
  split
  next h =>
    split
    · exact ⟨h.1,h.2.le⟩
    · split <;> exact ⟨h.1,h.2.le⟩
  next => exact ⟨hs,le_rfl⟩

theorem finish_cg_trial_not_converged {d : Nat} (radius : ℚ) (g : QPoint d) (H : QPoint d → QPoint d)
    (s out : CGState d) (trial : CGTrial d) : finishCGTrial radius g H s trial ≠ .converged out := by
  unfold finishCGTrial
  split
  · split
    · simp
    · split <;> simp
  · simp

/-- Recompute the residual before reporting stationarity or proposing a
CG step. A non-descent direction or invalid input is unresolved. -/
def cgIteration {d : Nat} (radius tol : ℚ) (bits : Nat) (g : QPoint d) (H : QPoint d → QPoint d)
    (s : CGState d) : CGResult d :=
  let r := qadd g (H s.step)
  if radius ≤ 0 ∨ tol < 0 ∨ radius^2 < squaredNormQ s.step then .unresolved s
  else if dotQ r r ≤ tol^2 then .converged ⟨s.step,r,s.direction⟩
  else if 0 ≤ dotQ r s.direction then .unresolved s
  else finishCGTrial radius g H s (makeCGTrial radius bits g H s)

theorem cg_iteration_safe {d : Nat} (radius tol : ℚ) (bits : Nat) (g : QPoint d) (H : QPoint d → QPoint d)
    (s : CGState d) (hs : squaredNormQ s.step ≤ radius^2) :
    let out := (cgIteration radius tol bits g H s).state.step
    squaredNormQ out ≤ radius^2 ∧ quadraticModel g H out ≤ quadraticModel g H s.step := by
  unfold cgIteration
  dsimp only
  split
  · exact ⟨hs,le_rfl⟩
  · split
    · exact ⟨hs,le_rfl⟩
    · split
      · exact ⟨hs,le_rfl⟩
      · exact finish_cg_trial_safe radius g H s _ hs

theorem cg_converged_residual {d : Nat} (radius tol : ℚ) (bits : Nat) (g : QPoint d) (H : QPoint d → QPoint d)
    (s out : CGState d) (h : cgIteration radius tol bits g H s = .converged out) :
    0 ≤ tol ∧ dotQ (qadd g (H out.step)) (qadd g (H out.step)) ≤ tol^2 := by
  unfold cgIteration at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i valid
    split at h
    next hr =>
      cases h
      exact ⟨le_of_not_gt (fun ht => valid (Or.inr (Or.inl ht))),hr⟩
    next =>
      split at h
      · contradiction
      · exact False.elim (finish_cg_trial_not_converged radius g H s out _ h)

/-- Fixed iteration budget. A boundary, negative curvature, residual
or unresolved outcome terminates the inner solver immediately. -/
def cgRun {d : Nat} (radius tol : ℚ) (bits : Nat) (g : QPoint d) (H : QPoint d → QPoint d) : Nat → CGState d → CGResult d
  | 0,s => .unresolved s
  | n+1,s => match cgIteration radius tol bits g H s with
    | .progress t => cgRun radius tol bits g H n t
    | other => other

theorem cg_run_safe {d : Nat} (radius tol : ℚ) (bits n : Nat) (g : QPoint d) (H : QPoint d → QPoint d)
    (s : CGState d) (hs : squaredNormQ s.step ≤ radius^2) :
    let out := (cgRun radius tol bits g H n s).state.step
    squaredNormQ out ≤ radius^2 ∧ quadraticModel g H out ≤ quadraticModel g H s.step := by
  induction n generalizing s with
  | zero => exact ⟨hs,le_rfl⟩
  | succ n ih =>
    have h := cg_iteration_safe radius tol bits g H s hs
    dsimp only at h
    cases he : cgIteration radius tol bits g H s with
    | progress t =>
      rw [he] at h
      have ht := ih t h.1
      simpa [cgRun,he] using And.intro ht.1 (ht.2.trans h.2)
    | converged t | boundary t | negativeCurvature t | unresolved t =>
      rw [he] at h
      simpa [cgRun,he] using h

end AxiomInfer.Optimization

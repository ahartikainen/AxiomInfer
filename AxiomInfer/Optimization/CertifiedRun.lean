import AxiomInfer.Optimization.LBFGS
import AxiomInfer.Optimization.NumericalSearch
import AxiomInfer.Numerics.LocalBinaryRound
import AxiomInfer.Core.Model

set_option autoImplicit false
namespace AxiomInfer.Optimization

open AxiomInfer.Numerics

abbrev QPoint (d : Nat) := Fin d → ℚ

def asReal {d : Nat} (x : QPoint d) : RVec d := fun i => x i

def pointBoxes {d : Nat} (x : QPoint d) : IVec d := fun i => RatInterval.point (x i)

theorem point_boxes_sound {d : Nat} (x : QPoint d) : boxVectorContains (pointBoxes x) (asReal x) :=
  fun i => rat_point_sound (x i)

/-- Certified stationarity is a coordinatewise gradient norm bound, not a
claim to be at a global or local minimum. -/
def stationary {d : Nat} (g : IVec d) (tol : ℚ) : Bool :=
  decide (0 ≤ tol ∧ ∀ i, -tol ≤ (g i).lo ∧ (g i).hi ≤ tol)

theorem stationary_sound {d : Nat} (g : IVec d) (grad : RVec d) (tol : ℚ)
    (hg : boxVectorContains g grad) (h : stationary g tol = true) : ∀ i, |grad i| ≤ (tol : ℝ) := by
  have hh : 0 ≤ tol ∧ ∀ i, -tol ≤ (g i).lo ∧ (g i).hi ≤ tol := of_decide_eq_true h
  intro i
  have hl : -(tol : ℝ) ≤ (g i).lo := by exact_mod_cast (hh.2 i).1
  have hu : ((g i).hi : ℝ) ≤ tol := by exact_mod_cast (hh.2 i).2
  exact abs_le.mpr ⟨le_trans hl (hg i).1,le_trans (hg i).2 hu⟩

def move {d : Nat} (x v : QPoint d) (s : ℚ) : QPoint d := fun i => x i+s*v i

def searchPoint {d : Nat} (p : Nat) (eval : QPoint d → RatInterval) (grad : IVec d)
    (x direction : QPoint d) (c : ℚ) (steps : List ℚ) : Option (QPoint d) :=
  (searchArmijo (eval x) (vectorDot p grad (pointBoxes direction)) c
    (fun s => eval (move x direction s)) steps).map (move x direction)

/-- The selected direction is an actual rational point vector, not an
unrealizable interval. A certified directional derivative and objective
suffice for descent even if the computed quasi-Newton direction is
rounded. -/
theorem search_point_descent {d : Nat} (p : Nat) (eval : QPoint d → RatInterval) (grad : IVec d)
    (f : RVec d → ℝ) (g : RVec d) (x direction out : QPoint d) (c : ℚ) (steps : List ℚ)
    (he : ∀ q, Contains (eval q).real (f (asReal q))) (hg : boxVectorContains grad g)
    (h : searchPoint p eval grad x direction c steps = some out) : f (asReal out) < f (asReal x) := by
  unfold searchPoint at h
  let slope := vectorDot p grad (pointBoxes direction)
  cases hs : searchArmijo (eval x) slope c (fun s => eval (move x direction s)) steps with
  | none => simp [slope] at hs; simp [hs] at h
  | some t =>
    change (searchArmijo (eval x) slope c (fun s => eval (move x direction s)) steps).map (move x direction) = some out at h
    rw [hs] at h
    have heq : move x direction t = out := Option.some.inj h
    rw [← heq]
    exact search_armijo_descent (eval x) slope c (fun s => eval (move x direction s))
      (fun s => f (asReal (move x direction s))) (f (asReal x)) (dotR g (asReal direction)) steps t
      (he x) (vector_dot_sound p _ _ _ _ hg (point_boxes_sound direction)) (fun s => he _) hs

/-- Keep only curvature pairs whose interval certificate proves strictly
positive curvature. In particular, a zero or ambiguous curvature pair
must never cause a reciprocal of zero. Newest pair is first. -/
def rememberPair {d : Nat} (p maxHistory : Nat) (pair : Correction (IVec d))
    (history : List (Correction (IVec d))) : List (Correction (IVec d)) :=
  (if 0 < (vectorDot p pair.s pair.y).lo then pair::history else history).take maxHistory

theorem remember_pair_bounded {d : Nat} (p m : Nat) (pair : Correction (IVec d))
    (history : List (Correction (IVec d))) : (rememberPair p m pair history).length ≤ m := by
  simp [rememberPair]

theorem curvature_certificate {d : Nat} (p : Nat) (pair : Correction (IVec d))
    (real : Correction (RVec d)) (h : pairContains pair real) (hp : 0 < (vectorDot p pair.s pair.y).lo) :
    0 < dotR real.s real.y := by
  have hl : (0 : ℝ) < (vectorDot p pair.s pair.y).lo := by exact_mod_cast hp
  exact lt_of_lt_of_le hl (vector_dot_sound p _ _ _ _ h.1 h.2).1

structure LBFGSState (d : Nat) where
  position : QPoint d
  history : List (Correction (IVec d))

inductive StepResult (d : Nat) where
  | progress : LBFGSState d → StepResult d
  | stationary : StepResult d
  | unresolved : StepResult d

/-- One complete bounded L-BFGS iteration: certify stationarity, apply the
interval two-loop recursion, pick a rational descent direction, perform
Armijo search, then update the limited-memory curvature history. -/
def lbfgsStep {d : Nat} (p memory : Nat) (gamma tol armijo : ℚ) (steps : List ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d) (s : LBFGSState d) : StepResult d :=
  let g := grad s.position
  if stationary g tol then .stationary else
    match boxLBFGS p (RatInterval.point gamma) s.history g with
    | none => .unresolved
    | some v =>
      let direction : QPoint d := fun i => -(v i).midpoint
      match searchPoint p eval g s.position direction armijo steps with
      | none => .unresolved
      | some x =>
        let pair : Correction (IVec d) := ⟨pointBoxes (fun i => x i-s.position i),
          fun i => (grad x i).sub (g i)⟩
        .progress ⟨x,rememberPair p memory pair s.history⟩

theorem lbfgs_step_descent {d : Nat} (p m : Nat) (gamma tol c : ℚ) (steps : List ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d) (f : RVec d → ℝ) (g : QPoint d → RVec d)
    (s out : LBFGSState d) (he : ∀ q, Contains (eval q).real (f (asReal q)))
    (hg : ∀ q, boxVectorContains (grad q) (g q))
    (h : lbfgsStep p m gamma tol c steps eval grad s = .progress out) :
    f (asReal out.position) < f (asReal s.position) ∧ out.history.length ≤ m := by
  unfold lbfgsStep at h
  dsimp only at h
  split at h
  next => contradiction
  next =>
    split at h
    next => contradiction
    next v hv =>
      split at h
      next => contradiction
      next x hx =>
        injection h with hh
        rw [← hh]
        exact ⟨search_point_descent p eval (grad s.position) f (g s.position) s.position _ x c steps he (hg _) hx,
          remember_pair_bounded _ _ _ _⟩

theorem lbfgs_step_stationary {d : Nat} (p m : Nat) (gamma tol c : ℚ) (steps : List ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d) (g : RVec d) (s : LBFGSState d)
    (hg : boxVectorContains (grad s.position) g)
    (h : lbfgsStep p m gamma tol c steps eval grad s = .stationary) : ∀ i, |g i| ≤ (tol : ℝ) := by
  unfold lbfgsStep at h
  dsimp only at h
  split at h
  next hs => exact stationary_sound _ _ _ hg hs
  next => split at h <;> (try contradiction); split at h <;> contradiction

/-- A bounded runner stops at the first non-progress status. Fuel exhaustion
never claims convergence; the returned state is the last certified point. -/
def runSteps {d : Nat} (step : LBFGSState d → StepResult d) : Nat → LBFGSState d → LBFGSState d
  | 0,s => s
  | n+1,s => match step s with
    | .progress next => runSteps step n next
    | _ => s

theorem run_steps_nonincrease {d : Nat} (step : LBFGSState d → StepResult d) (f : RVec d → ℝ)
    (h : ∀ s out, step s = .progress out → f (asReal out.position) < f (asReal s.position))
    (n : Nat) (s : LBFGSState d) : f (asReal (runSteps step n s).position) ≤ f (asReal s.position) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runSteps]
    split
    next out he => exact le_trans (ih out) (h s out he).le
    next => rfl

end AxiomInfer.Optimization

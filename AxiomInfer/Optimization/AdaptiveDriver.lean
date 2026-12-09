import AxiomInfer.Optimization.SafeProgress

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics
open scoped BigOperators

structure AdaptiveConfig where
  precision : Nat
  bits : Nat
  inner : Nat
  tol : ℚ
  ratio : ℚ
  rate : ℚ
  smoothness : ℚ
  rescueStep : ℚ
  floor : ℚ
  cap : ℚ
  shrink : ℚ
  grow : ℚ

structure AdaptiveState (d : Nat) where
  point : QPoint d
  radius : ℚ

inductive AdaptiveOutcome (d : Nat) where
  | progress : AdaptiveState d → AdaptiveOutcome d
  | stationary : AdaptiveOutcome d
  | unresolved : AdaptiveOutcome d

/-- The primary trust-region step is tried first. On failure, a certified
smooth gradient rescue is allowed outside the trust region; it is NOT
reported as a successful trust-region subproblem. The radius is shrunk
on rescue and enlarged on primary acceptance, always with a floor. -/
def adaptiveStep {d : Nat} (c : AdaptiveConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (s : AdaptiveState d) : AdaptiveOutcome d :=
  match trustNewtonStep c.precision c.bits c.inner s.radius c.tol c.ratio c.rate c.smoothness eval grad model H s.point with
  | .stationary => .stationary
  | .progress y => .progress ⟨y,updateRadius c.floor c.cap c.shrink c.grow s.radius true⟩
  | .unresolved => match gradientFallback c.precision c.smoothness c.rescueStep (grad s.point) s.point with
    | none => .unresolved
    | some y => .progress ⟨y,updateRadius c.floor c.cap c.shrink c.grow s.radius false⟩

theorem adaptive_progress_radius {d : Nat} (c : AdaptiveConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (s out : AdaptiveState d) (hc : c.floor ≤ c.cap)
    (ho : adaptiveStep c eval grad model H s = .progress out) : c.floor ≤ out.radius ∧ out.radius ≤ c.cap := by
  unfold adaptiveStep at ho
  split at ho
  · contradiction
  · cases ho; exact update_radius_bounds _ _ _ _ _ hc true
  · split at ho
    · contradiction
    · cases ho; exact update_radius_bounds _ _ _ _ _ hc false

theorem adaptive_step_stationary {d : Nat} (c : AdaptiveConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (s : AdaptiveState d) (g : RVec d) (hg : boxVectorContains (grad s.point) g)
    (ho : adaptiveStep c eval grad model H s = .stationary) : ∀ i, |g i| ≤ (c.tol : ℝ) := by
  unfold adaptiveStep at ho
  split at ho
  next ht => exact trust_newton_stationary _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg ht
  next => contradiction
  next => split at ho <;> contradiction

theorem adaptive_step_progress {d : Nat} (c : AdaptiveConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (f : RVec d → ℝ) (g : QPoint d → RVec d) (m : QPoint d → QPoint d → ℝ) (s out : AdaptiveState d)
    (hr : c.rate ≤ c.rescueStep/16)
    (hf : ∀ q, Contains (eval q).real (f (asReal q))) (hg : ∀ q, boxVectorContains (grad q) (g q))
    (hm : ∀ q v, Contains (model q v).real (m q v))
    (hmodel : ∀ w : QPoint d, f (asReal (move s.point w (-c.rescueStep))) ≤ f (asReal s.point)-(c.rescueStep : ℝ)*dotR (g s.point) (asReal w)+
      (c.smoothness : ℝ)*(c.rescueStep : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (ho : adaptiveStep c eval grad model H s = .progress out) :
    f (asReal out.point) < f (asReal s.point) ∧ (c.rate : ℝ)*dotR (g s.point) (g s.point) ≤ f (asReal s.point)-f (asReal out.point) := by
  unfold adaptiveStep at ho
  split at ho
  · contradiction
  next y ht =>
    cases ho
    exact trust_newton_progress _ _ _ _ _ _ _ _ _ _ _ _ f g m s.point y hf hg hm ht
  next ht =>
    split at ho
    · contradiction
    next y hy =>
      cases ho
      have hp := gradient_fallback_progress c.precision c.smoothness c.rescueStep (grad s.point) s.point y f (g s.point) (hg s.point) hmodel hy
      refine ⟨hp.2,?_⟩
      have hn : 0 ≤ dotR (g s.point) (g s.point) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hr' : (c.rate : ℝ) ≤ (c.rescueStep : ℝ)/16 := by exact_mod_cast hr
      have hb := mul_le_mul_of_nonneg_right hr' hn
      linarith [hp.1]

/-- Exact, nonzero point gradients and exact interval sum make the rescue
check total. A zero gradient with nonnegative tolerance is stationary.
This proves progress-or-stationary for this concrete arithmetic regime;
not for arbitrary interval widths. -/
theorem adaptive_exact_not_unresolved {d : Nat} (c : AdaptiveConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (s : AdaptiveState d) (w : QPoint d) (hw : grad s.point = pointBoxes w)
    (hL : 0 ≤ c.smoothness) (he : 0 < c.rescueStep) (hs : c.smoothness*c.rescueStep ≤ 1) (ht : 0 ≤ c.tol)
    (hpoint : vectorDot c.precision (pointBoxes w) (pointBoxes w) = RatInterval.point (squaredNormQ w)) :
    adaptiveStep c eval grad model H s ≠ .unresolved := by
  intro h
  unfold adaptiveStep at h
  split at h
  · contradiction
  · contradiction
  next hprimary =>
    have hn : 0 < squaredNormQ w := by
      by_contra hn
      have hzero : squaredNormQ w = 0 := le_antisymm (le_of_not_gt hn) (squared_norm_nonneg w)
      have hw0 (i : Fin d) : w i = 0 := by
        have hi : (w i)^2 ≤ squaredNormQ w := Finset.single_le_sum (f := fun j => (w j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hzero] at hi
        nlinarith
      have hstat : stationary (grad s.point) c.tol = true := by
        rw [hw,stationary]
        apply decide_eq_true
        exact ⟨ht,fun i => by simp [pointBoxes,RatInterval.point,hw0 i]; linarith⟩
      simp [trustNewtonStep,hstat] at hprimary
    have hb : gradientFallback c.precision c.smoothness c.rescueStep (grad s.point) s.point = some (move s.point w (-c.rescueStep)) := by
      have hmid : (fun i => (pointBoxes w i).midpoint) = w := by funext i; simp [pointBoxes,RatInterval.midpoint,RatInterval.point]
      unfold gradientFallback
      rw [hw,hmid,if_pos (gradient_fallback_exact_check _ _ _ _ hL he hs hn hpoint)]
    simp [hb] at h

/-- All-or-nothing progress trace for the bounded run. A separate caller
can inspect each step to distinguish certified stationarity from an
unresolved certificate. The trace never counts either as progress. -/
def adaptivePath {d : Nat} (step : AdaptiveState d → AdaptiveOutcome d) : Nat → AdaptiveState d → List (AdaptiveState d)
  | 0,s => [s]
  | n+1,s => match step s with
    | .progress t => s::adaptivePath step n t
    | _ => [s]

theorem adaptive_path_nonempty {d : Nat} (step : AdaptiveState d → AdaptiveOutcome d) (n : Nat) (s : AdaptiveState d) :
    adaptivePath step n s ≠ [] := by
  cases n with
  | zero => simp [adaptivePath]
  | succ n => simp only [adaptivePath]; split <;> simp

theorem adaptive_path_length {d : Nat} (step : AdaptiveState d → AdaptiveOutcome d) (n : Nat) (s : AdaptiveState d) :
    (adaptivePath step n s).length ≤ n+1 := by
  induction n generalizing s with
  | zero => simp [adaptivePath]
  | succ n ih =>
    simp only [adaptivePath]
    split
    next t ht =>
      have hb := ih t
      simp only [List.length_cons]; omega
    next => simp

/-- The progress trace excludes the terminal state and therefore never
charges a rejected or unresolved attempt to the descent budget. -/
def acceptedStates {d : Nat} (step : AdaptiveState d → AdaptiveOutcome d) : Nat → AdaptiveState d → List (AdaptiveState d)
  | 0,_ => []
  | n+1,s => match step s with
    | .progress t => s::acceptedStates step n t
    | _ => []

def adaptiveFinal {d : Nat} (step : AdaptiveState d → AdaptiveOutcome d) : Nat → AdaptiveState d → AdaptiveState d
  | 0,s => s
  | n+1,s => match step s with
    | .progress t => adaptiveFinal step n t
    | _ => s

theorem adaptive_accepted_budget {d : Nat} (step : AdaptiveState d → AdaptiveOutcome d)
    (F G : AdaptiveState d → ℝ) (rate : ℝ)
    (hs : ∀ s t, step s = .progress t → rate*G s ≤ F s-F t)
    (n : Nat) (s : AdaptiveState d) :
    rate*((acceptedStates step n s).map G).sum ≤ F s-F (adaptiveFinal step n s) := by
  induction n generalizing s with
  | zero => simp [acceptedStates,adaptiveFinal]
  | succ n ih =>
    cases h : step s with
    | stationary => simp [acceptedStates,adaptiveFinal,h]
    | unresolved => simp [acceptedStates,adaptiveFinal,h]
    | progress t =>
      simp only [acceptedStates,adaptiveFinal,h,List.map_cons,List.sum_cons,mul_add]
      linarith only [hs s t h,ih t]

/-- The actual bounded adaptive driver inherits the accepted-step
stationarity budget. The rate is common to both primary and rescue
branches; failed attempts are never counted as accepted steps. -/
theorem adaptive_run_budget {d : Nat} (c : AdaptiveConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (f : RVec d → ℝ) (g : QPoint d → RVec d) (m : QPoint d → QPoint d → ℝ)
    (hr : c.rate ≤ c.rescueStep/16) (hf : ∀ q, Contains (eval q).real (f (asReal q)))
    (hg : ∀ q, boxVectorContains (grad q) (g q)) (hm : ∀ q v, Contains (model q v).real (m q v))
    (hmodel : ∀ x w : QPoint d, f (asReal (move x w (-c.rescueStep))) ≤ f (asReal x)-(c.rescueStep : ℝ)*dotR (g x) (asReal w)+
      (c.smoothness : ℝ)*(c.rescueStep : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (lower : ℝ) (hl : ∀ x, lower ≤ f (asReal x)) (n : Nat) (s : AdaptiveState d) :
    (c.rate : ℝ)*((acceptedStates (adaptiveStep c eval grad model H) n s).map
      (fun t => dotR (g t.point) (g t.point))).sum ≤ f (asReal s.point)-lower := by
  have h := adaptive_accepted_budget (adaptiveStep c eval grad model H) (fun t => f (asReal t.point))
    (fun t => dotR (g t.point) (g t.point)) (c.rate : ℝ)
    (fun s t ht => (adaptive_step_progress c eval grad model H f g m s t hr hf hg hm (hmodel s.point) ht).2) n s
  exact h.trans (sub_le_sub_left (hl _) _)

end AxiomInfer.Optimization

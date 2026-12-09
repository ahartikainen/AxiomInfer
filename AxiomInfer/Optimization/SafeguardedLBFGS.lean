import AxiomInfer.Optimization.AdaptiveDriver

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics
open scoped BigOperators

/-- The conservative rescue uses exact rational endpoint sums. Unlike the
fast rounded reductions it introduces no additional rounding width. -/
def exactDotBox {d : Nat} (a b : IVec d) : RatInterval :=
  ⟨∑ i, (a i |>.mul (b i)).lo, ∑ i, (a i |>.mul (b i)).hi,
    Finset.sum_le_sum (fun i _ => ((a i).mul (b i)).ordered)⟩

theorem exact_dot_box_sound {d : Nat} (a b : IVec d) (x y : RVec d)
    (ha : boxVectorContains a x) (hb : boxVectorContains b y) :
    Contains (exactDotBox a b).real (dotR x y) := by
  change (↑(∑ i, ((a i).mul (b i)).lo) : ℝ) ≤ ∑ i, x i*y i ∧
    (∑ i, x i*y i) ≤ (↑(∑ i, ((a i).mul (b i)).hi) : ℝ)
  push_cast
  exact ⟨Finset.sum_le_sum (fun i _ => (rat_mul_sound _ _ _ _ (ha i) (hb i)).1),
    Finset.sum_le_sum (fun i _ => (rat_mul_sound _ _ _ _ (ha i) (hb i)).2)⟩

theorem exact_dot_point {d : Nat} (x y : QPoint d) :
    exactDotBox (pointBoxes x) (pointBoxes y) = RatInterval.point (∑ i, x i*y i) := by
  cases h : exactDotBox (pointBoxes x) (pointBoxes y) with
  | mk lo hi horder =>
    have hl := congrArg RatInterval.lo h
    have hh := congrArg RatInterval.hi h
    simp [exactDotBox,pointBoxes,RatInterval.point,RatInterval.mul] at hl hh
    subst lo; subst hi; rfl

/-- A relative-decrease gate for the actual L-BFGS candidate, using lower
actual improvement and upper gradient norm bounds. -/
def relativeDecrease {d : Nat} (rate : ℚ) (g : IVec d) (old new : RatInterval) : Bool :=
  decide (0 < rate ∧ 0 < old.lo-new.hi ∧ rate*(exactDotBox g g).hi ≤ old.lo-new.hi)

theorem relative_decrease_sound {d : Nat} (rate : ℚ) (g : IVec d) (grad : RVec d) (old new : RatInterval)
    (f0 f1 : ℝ) (hg : boxVectorContains g grad) (h0 : Contains old.real f0) (h1 : Contains new.real f1)
    (h : relativeDecrease rate g old new = true) : f1 < f0 ∧ (rate : ℝ)*dotR grad grad ≤ f0-f1 := by
  have hh : 0 < rate ∧ 0 < old.lo-new.hi ∧ rate*(exactDotBox g g).hi ≤ old.lo-new.hi := of_decide_eq_true h
  have hr : 0 < (rate : ℝ) := by exact_mod_cast hh.1
  have hpos : (0 : ℝ) < (old.lo : ℝ)-new.hi := by exact_mod_cast hh.2.1
  have hbound : (rate : ℝ)*(exactDotBox g g).hi ≤ (old.lo : ℝ)-new.hi := by exact_mod_cast hh.2.2
  have hhi : dotR grad grad ≤ ((exactDotBox g g).hi : ℝ) := (exact_dot_box_sound g g grad grad hg hg).2
  have hb := mul_le_mul_of_nonneg_left hhi hr.le
  have hlo : (old.lo : ℝ) ≤ f0 := h0.1
  have hnew : f1 ≤ (new.hi : ℝ) := h1.2
  constructor <;> linarith

/-- Exact rational rescue, sharing the same mathematical descent rule
as the rounded gradient fallback. -/
def exactRescueCheck {d : Nat} (L eta : ℚ) (g : IVec d) (w : QPoint d) : Bool :=
  decide (0 ≤ L ∧ 0 < eta ∧ L*eta ≤ 1 ∧ 0 < squaredNormQ w ∧
    3*squaredNormQ w/4 ≤ (exactDotBox g (pointBoxes w)).lo ∧
    (exactDotBox g g).hi ≤ 4*squaredNormQ w)

def exactRescue {d : Nat} (L eta : ℚ) (g : IVec d) (x : QPoint d) : Option (QPoint d) :=
  let w : QPoint d := fun i => (g i).midpoint
  if exactRescueCheck L eta g w then some (move x w (-eta)) else none

theorem exact_rescue_sound {d : Nat} (L eta : ℚ) (g : IVec d) (x out : QPoint d)
    (f : RVec d → ℝ) (gr : RVec d) (hg : boxVectorContains g gr)
    (hmodel : ∀ w : QPoint d, f (asReal (move x w (-eta))) ≤ f (asReal x)-(eta : ℝ)*dotR gr (asReal w)+
      (L : ℝ)*(eta : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (h : exactRescue L eta g x = some out) :
    f (asReal out) < f (asReal x) ∧ (eta : ℝ)*dotR gr gr/16 ≤ f (asReal x)-f (asReal out) := by
  let w : QPoint d := fun i => (g i).midpoint
  change (if exactRescueCheck L eta g w then some (move x w (-eta)) else none) = some out at h
  split at h
  next hc =>
    rw [← Option.some.inj h]
    have hh : 0 ≤ L ∧ 0 < eta ∧ L*eta ≤ 1 ∧ 0 < squaredNormQ w ∧
        3*squaredNormQ w/4 ≤ (exactDotBox g (pointBoxes w)).lo ∧
        (exactDotBox g g).hi ≤ 4*squaredNormQ w := of_decide_eq_true hc
    have he : 0 < (eta : ℝ) := by exact_mod_cast hh.2.1
    have hl : (L : ℝ)*(eta : ℝ) ≤ 1 := by exact_mod_cast hh.2.2.1
    have hw : 0 < dotR (asReal w) (asReal w) := by rw [← cast_norm_sq]; exact_mod_cast hh.2.2.2.1
    have hdir : 3*dotR (asReal w) (asReal w)/4 ≤ dotR gr (asReal w) := by
      rw [← cast_norm_sq]
      exact (by exact_mod_cast hh.2.2.2.2.1 : 3*(squaredNormQ w : ℝ)/4 ≤ (exactDotBox g (pointBoxes w)).lo).trans
        (exact_dot_box_sound _ _ _ _ hg (point_boxes_sound w)).1
    have hnorm : dotR gr gr ≤ 4*dotR (asReal w) (asReal w) := by
      rw [← cast_norm_sq]
      have hhi : dotR gr gr ≤ ((exactDotBox g g).hi : ℝ) := (exact_dot_box_sound _ _ _ _ hg hg).2
      exact hhi.trans (by exact_mod_cast hh.2.2.2.2.2)
    have hd := mul_le_mul_of_nonneg_left hdir he.le
    have hcurv := mul_le_mul_of_nonneg_right hl (show 0 ≤ (eta : ℝ)*dotR (asReal w) (asReal w) by positivity)
    have hnn := mul_le_mul_of_nonneg_left hnorm he.le
    have hpos := mul_pos he hw
    constructor <;> nlinarith only [hmodel w,hd,hcurv,hnn,hpos]
  next => contradiction

theorem exact_rescue_point_success {d : Nat} (L eta : ℚ) (x w : QPoint d)
    (hL : 0 ≤ L) (he : 0 < eta) (hs : L*eta ≤ 1) (hn : 0 < squaredNormQ w) :
    exactRescue L eta (pointBoxes w) x = some (move x w (-eta)) := by
  have hmid : (fun i => (pointBoxes w i).midpoint) = w := by
    funext i; simp [pointBoxes,RatInterval.midpoint,RatInterval.point]
  unfold exactRescue
  rw [hmid]
  apply if_pos
  unfold exactRescueCheck
  rw [exact_dot_point]
  have heq : (∑ i, w i*w i) = squaredNormQ w := by simp [squaredNormQ,pow_two]
  rw [heq]
  apply decide_eq_true
  exact ⟨hL,he,hs,hn,by change 3*squaredNormQ w/4 ≤ squaredNormQ w; linarith,
    by change squaredNormQ w ≤ 4*squaredNormQ w; linarith⟩

structure SafeguardedConfig where
  bits : Nat
  memory : Nat
  gamma : ℚ
  tol : ℚ
  armijo : ℚ
  steps : List ℚ
  rate : ℚ
  smoothness : ℚ
  rescueStep : ℚ

/-- Keep the L-BFGS fast candidate only if it meets a quantitative
progress certificate. Otherwise use a certified gradient rescue, resetting
history to avoid carrying an unsuitable inverse-Hessian approximation. -/
def safeguardedLBFGS {d : Nat} (c : SafeguardedConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (s : LBFGSState d) : StepResult d :=
  let rescue := fun _ : Unit => match exactRescue c.smoothness c.rescueStep (grad s.position) s.position with
    | none => .unresolved
    | some x => .progress ⟨x,[]⟩
  match lbfgsStep c.bits c.memory c.gamma c.tol c.armijo c.steps eval grad s with
  | .stationary => .stationary
  | .unresolved => rescue ()
  | .progress t => if relativeDecrease c.rate (grad s.position) (eval s.position) (eval t.position) then .progress t else rescue ()

theorem safeguarded_stationary {d : Nat} (c : SafeguardedConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (s : LBFGSState d) (g : RVec d) (hg : boxVectorContains (grad s.position) g)
    (h : safeguardedLBFGS c eval grad s = .stationary) : ∀ i, |g i| ≤ (c.tol : ℝ) := by
  unfold safeguardedLBFGS at h
  dsimp only at h
  split at h
  next hbase => exact lbfgs_step_stationary _ _ _ _ _ _ _ _ _ _ hg hbase
  next => split at h <;> contradiction
  next => split at h; contradiction; split at h <;> contradiction

theorem safeguarded_progress {d : Nat} (c : SafeguardedConfig) (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (s out : LBFGSState d) (f : RVec d → ℝ) (g : QPoint d → RVec d)
    (hf : ∀ x, Contains (eval x).real (f (asReal x))) (hg : ∀ x, boxVectorContains (grad x) (g x))
    (hr : c.rate ≤ c.rescueStep/16)
    (hmodel : ∀ w : QPoint d, f (asReal (move s.position w (-c.rescueStep))) ≤ f (asReal s.position)-(c.rescueStep : ℝ)*dotR (g s.position) (asReal w)+
      (c.smoothness : ℝ)*(c.rescueStep : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (h : safeguardedLBFGS c eval grad s = .progress out) :
    f (asReal out.position) < f (asReal s.position) ∧ (c.rate : ℝ)*dotR (g s.position) (g s.position) ≤ f (asReal s.position)-f (asReal out.position) := by
  have rescue (x : QPoint d) (hx : exactRescue c.smoothness c.rescueStep (grad s.position) s.position = some x) :
      f (asReal x) < f (asReal s.position) ∧ (c.rate : ℝ)*dotR (g s.position) (g s.position) ≤ f (asReal s.position)-f (asReal x) := by
    have hp := exact_rescue_sound c.smoothness c.rescueStep _ _ _ f _ (hg _) hmodel hx
    have hn : 0 ≤ dotR (g s.position) (g s.position) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hr' : (c.rate : ℝ) ≤ (c.rescueStep : ℝ)/16 := by exact_mod_cast hr
    exact ⟨hp.1,(mul_le_mul_of_nonneg_right hr' hn).trans (by linarith [hp.2])⟩
  unfold safeguardedLBFGS at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    next x hx => cases h; exact rescue x hx
  next t ht =>
    split at h
    next hc => cases h; exact relative_decrease_sound _ _ _ _ _ _ _ (hg _) (hf _) (hf _) hc
    next =>
      split at h
      · contradiction
      next x hx => cases h; exact rescue x hx

/-- Precision escalation retries a whole update at the same state. It
never uses an uncertified candidate or changes history on failure. -/
def tryLBFGSPrecisions {d : Nat} (step : Nat → LBFGSState d → StepResult d) (s : LBFGSState d) : List Nat → StepResult d
  | [] => .unresolved
  | p::rest => match step p s with
    | .unresolved => tryLBFGSPrecisions step s rest
    | result => result

theorem precision_result_witness {d : Nat} (step : Nat → LBFGSState d → StepResult d) (s : LBFGSState d)
    (ps : List Nat) (out : StepResult d) (hn : out ≠ .unresolved)
    (h : tryLBFGSPrecisions step s ps = out) : ∃ p ∈ ps, step p s = out := by
  induction ps with
  | nil => exact False.elim (hn h.symm)
  | cons p rest ih =>
    cases hp : step p s with
    | unresolved =>
      obtain ⟨q,hq,he⟩ := ih (by simpa [tryLBFGSPrecisions,hp] using h)
      exact ⟨q,List.mem_cons_of_mem _ hq,he⟩
    | stationary => exact ⟨p,List.mem_cons_self, hp.trans (by simpa [tryLBFGSPrecisions,hp] using h)⟩
    | progress t => exact ⟨p,List.mem_cons_self, hp.trans (by simpa [tryLBFGSPrecisions,hp] using h)⟩

theorem precision_unresolved_iff {d : Nat} (step : Nat → LBFGSState d → StepResult d) (s : LBFGSState d) (ps : List Nat) :
    tryLBFGSPrecisions step s ps = .unresolved ↔ ∀ p ∈ ps, step p s = .unresolved := by
  induction ps with
  | nil => simp [tryLBFGSPrecisions]
  | cons p rest ih =>
    cases hp : step p s <;> simp [tryLBFGSPrecisions,hp,ih]

/-- The actual precision-escalating safeguarded reference inherits the
finite-horizon stationarity bound from its uniformly certified steps. -/
theorem safeguarded_precision_stationarity {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (ps : List Nat) (path : Nat → LBFGSState d) (F G : LBFGSState d → ℝ)
    (rate lower tolSq : ℝ) (n : Nat) (hr : 0 < rate) (hF : ∀ s, lower ≤ F s)
    (hs : ∀ p ∈ ps, ∀ s out, step p s = .progress out → rate*G s ≤ F s-F out)
    (hp : ∀ k < n, tryLBFGSPrecisions step (path k) ps = .progress (path (k+1)))
    (hbudget : F (path 0)-lower < rate*(n:ℝ)*tolSq) : ∃ k < n, G (path k) < tolSq := by
  apply sufficient_decrease_stationarity (F ∘ path) (G ∘ path) rate lower tolSq n hr (fun k => hF _)
  · intro k hk
    obtain ⟨p,hm,he⟩ := precision_result_witness step (path k) ps (.progress (path (k+1))) (by intro h; contradiction) (hp k hk)
    exact hs p hm _ _ he
  · exact hbudget

end AxiomInfer.Optimization

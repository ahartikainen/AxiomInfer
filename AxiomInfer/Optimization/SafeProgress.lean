import AxiomInfer.Optimization.TrustConvergence

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics
open scoped BigOperators

/-- A fallback gradient update with a strict relative descent certificate.
The true gradient need not equal its rational midpoint. The certificate
uses lower directional and upper gradient-norm bounds, so it remains
valid when interval arithmetic is conservative. -/
def gradientFallbackCheck {d : Nat} (p : Nat) (L eta : ℚ) (g : IVec d) (w : QPoint d) : Bool :=
  decide (0 ≤ L ∧ 0 < eta ∧ L*eta ≤ 1 ∧ 0 < squaredNormQ w ∧
    3*squaredNormQ w/4 ≤ (vectorDot p g (pointBoxes w)).lo ∧
    (vectorDot p g g).hi ≤ 4*squaredNormQ w)

def gradientFallback {d : Nat} (p : Nat) (L eta : ℚ) (g : IVec d) (x : QPoint d) : Option (QPoint d) :=
  let w : QPoint d := fun i => (g i).midpoint
  if gradientFallbackCheck p L eta g w then some (move x w (-eta)) else none

theorem cast_norm_sq {d : Nat} (w : QPoint d) : (squaredNormQ w : ℝ) = dotR (asReal w) (asReal w) := by
  unfold squaredNormQ dotR asReal
  simp [Rat.cast_sum,pow_two]

theorem gradient_fallback_sound {d : Nat} (p : Nat) (L eta : ℚ) (g : IVec d) (w : QPoint d) (gr : RVec d)
    (hg : boxVectorContains g gr) (old new : ℝ)
    (hmodel : new ≤ old-(eta : ℝ)*dotR gr (asReal w)+(L : ℝ)*(eta : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (h : gradientFallbackCheck p L eta g w = true) :
    new ≤ old-(eta : ℝ)*dotR gr gr/16 ∧ new < old := by
  have hh : 0 ≤ L ∧ 0 < eta ∧ L*eta ≤ 1 ∧ 0 < squaredNormQ w ∧
      3*squaredNormQ w/4 ≤ (vectorDot p g (pointBoxes w)).lo ∧
      (vectorDot p g g).hi ≤ 4*squaredNormQ w := of_decide_eq_true h
  have he : 0 < (eta : ℝ) := by exact_mod_cast hh.2.1
  have hl : (L : ℝ)*(eta : ℝ) ≤ 1 := by exact_mod_cast hh.2.2.1
  have hw : 0 < dotR (asReal w) (asReal w) := by rw [← cast_norm_sq]; exact_mod_cast hh.2.2.2.1
  have hdir : 3*dotR (asReal w) (asReal w)/4 ≤ dotR gr (asReal w) := by
    rw [← cast_norm_sq]
    exact (by exact_mod_cast hh.2.2.2.2.1 : 3*(squaredNormQ w : ℝ)/4 ≤ (vectorDot p g (pointBoxes w)).lo).trans
      (vector_dot_sound p _ _ _ _ hg (point_boxes_sound w)).1
  have hnorm : dotR gr gr ≤ 4*dotR (asReal w) (asReal w) := by
    rw [← cast_norm_sq]
    have hu : ((vectorDot p g g).hi : ℝ) ≤ 4*(squaredNormQ w : ℝ) := by exact_mod_cast hh.2.2.2.2.2
    exact (vector_dot_sound p _ _ _ _ hg hg).2.trans hu
  have hd := mul_le_mul_of_nonneg_left hdir he.le
  have hcurv := mul_le_mul_of_nonneg_right hl (show 0 ≤ (eta : ℝ)*dotR (asReal w) (asReal w) by positivity)
  have hnn := mul_le_mul_of_nonneg_left hnorm he.le
  have hpos := mul_pos he hw
  constructor <;> nlinarith only [hmodel,hd,hcurv,hnn,hpos]

/-- An executable point update with a quantitative true-objective bound.
The smooth upper model is a mathematical assumption on the actual
segment, not inferred from a midpoint Hessian. -/
theorem gradient_fallback_progress {d : Nat} (p : Nat) (L eta : ℚ) (g : IVec d) (x out : QPoint d)
    (f : RVec d → ℝ) (gr : RVec d) (hg : boxVectorContains g gr)
    (hmodel : ∀ w : QPoint d, f (asReal (move x w (-eta))) ≤ f (asReal x)-(eta : ℝ)*dotR gr (asReal w)+
      (L : ℝ)*(eta : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (h : gradientFallback p L eta g x = some out) :
    f (asReal out) ≤ f (asReal x)-(eta : ℝ)*dotR gr gr/16 ∧ f (asReal out) < f (asReal x) := by
  unfold gradientFallback at h
  dsimp only at h
  split at h
  next hc =>
    rw [← Option.some.inj h]
    exact gradient_fallback_sound p L eta g _ gr hg _ _ (hmodel _) hc
  next => contradiction

/-- With exact point data, a nonzero gradient always passes the check.
Use p-independent exact sums here; the interval sum may add outward
rounding, so require the actual computed interval to be exact. -/
theorem gradient_fallback_exact_check {d : Nat} (p : Nat) (L eta : ℚ) (w : QPoint d)
    (hL : 0 ≤ L) (he : 0 < eta) (hs : L*eta ≤ 1) (hn : 0 < squaredNormQ w)
    (hpoint : vectorDot p (pointBoxes w) (pointBoxes w) = RatInterval.point (squaredNormQ w)) :
    gradientFallbackCheck p L eta (pointBoxes w) w = true := by
  unfold gradientFallbackCheck
  rw [hpoint]
  apply decide_eq_true
  exact ⟨hL,he,hs,hn,by change 3*squaredNormQ w/4 ≤ squaredNormQ w; linarith,
    by change squaredNormQ w ≤ 4*squaredNormQ w; linarith⟩

/-- A trusted outer optimizer can try a fast direction first, then a
certified gradient fallback, without losing the quantified descent law.
Both branches use the same gradient and position. -/
def preferProgress {S : Type*} (fast fallback : Option S) : Option S :=
  match fast with | some out => some out | none => fallback

theorem prefer_progress_sound {S : Type*} (fast fallback : Option S) (P : S → Prop)
    (hf : ∀ out, fast = some out → P out) (hb : ∀ out, fallback = some out → P out)
    (out : S) (h : preferProgress fast fallback = some out) : P out := by
  cases hfast : fast with
  | none => exact hb out (by simpa [preferProgress,hfast] using h)
  | some z => exact hf out (by simpa [preferProgress,hfast] using h)

/-- Backtracking radius adaptation, with an explicit positive floor.
The floor prevents an accepted-step stationarity bound from degenerating
merely because rejected candidates were attempted. A model must still
certify the fallback at the floor; there is no unconditional progress. -/
def updateRadius (floor cap shrink grow radius : ℚ) (accepted : Bool) : ℚ :=
  min cap (max floor ((if accepted then grow else shrink)*radius))

theorem update_radius_bounds (floor cap shrink grow radius : ℚ) (h : floor ≤ cap) (accepted : Bool) :
    floor ≤ updateRadius floor cap shrink grow radius accepted ∧ updateRadius floor cap shrink grow radius accepted ≤ cap := by
  unfold updateRadius
  exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

end AxiomInfer.Optimization

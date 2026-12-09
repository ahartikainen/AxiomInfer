import AxiomInfer.Optimization.NewtonCG

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics
open scoped BigOperators

theorem squared_norm_scale {d : Nat} (t : ℚ) (g : QPoint d) :
    squaredNormQ (qscale t g) = t^2*squaredNormQ g := by
  unfold squaredNormQ qscale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

/-- Cauchy fallback with a rational, conservative length cap. No sqrt
rounding can put the candidate outside the trust region. L bounds the
absolute directional curvature and the objective upper model. -/
def safeCauchyScale {d : Nat} (radius L : ℚ) (g : QPoint d) : ℚ :=
  min (radius/(1+squaredNormQ g)) (1/(1+L))

def safeCauchyStep {d : Nat} (radius L : ℚ) (g : QPoint d) : QPoint d :=
  qscale (-safeCauchyScale radius L g) g

theorem safe_cauchy_scale_positive {d : Nat} (radius L : ℚ) (g : QPoint d)
    (hr : 0 < radius) (hL : 0 ≤ L) : 0 < safeCauchyScale radius L g := by
  unfold safeCauchyScale
  have ha := squared_norm_nonneg g
  positivity

theorem safe_cauchy_scaled_curvature {d : Nat} (radius L : ℚ) (g : QPoint d)
    (hr : 0 < radius) (hL : 0 ≤ L) : safeCauchyScale radius L g * L ≤ 1 := by
  have ht : safeCauchyScale radius L g ≤ 1/(1+L) := min_le_right _ _
  have hh := (le_div_iff₀ (show 0 < 1+L by linarith)).mp ht
  have hp := safe_cauchy_scale_positive radius L g hr hL
  nlinarith only [hh,hp]

theorem safe_cauchy_feasible {d : Nat} (radius L : ℚ) (g : QPoint d)
    (hr : 0 < radius) (hL : 0 ≤ L) : squaredNormQ (safeCauchyStep radius L g) ≤ radius^2 := by
  let t := safeCauchyScale radius L g
  let a := squaredNormQ g
  have ht : 0 < t := safe_cauchy_scale_positive radius L g hr hL
  have ha : 0 ≤ a := squared_norm_nonneg _
  have hcap : t*(1+a) ≤ radius := (le_div_iff₀ (show 0 < 1+a by linarith)).mp (min_le_left _ _)
  have ha2 : a ≤ (1+a)^2 := by nlinarith only [ha,sq_nonneg a]
  have h1 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg t)
  have h2 := pow_le_pow_left₀ (show 0 ≤ t*(1+a) by positivity) hcap 2
  unfold safeCauchyStep
  rw [squared_norm_scale]
  change (-t)^2*a ≤ radius^2
  calc
    _ = t^2*a := by ring
    _ ≤ t^2*(1+a)^2 := h1
    _ = (t*(1+a))^2 := by ring
    _ ≤ _ := h2

/-- A positive scalar Cauchy step gives a quantitative model decrease
when absolute directional curvature is bounded by L times ||g||^2. -/
theorem cauchy_model_decrease_bounds {d : Nat} (radius L : ℚ) (g : QPoint d) (H : Fin d → Fin d → ℚ)
    (hr : 0 < radius) (hL : 0 ≤ L) (hH : |dotQ g (hvpQ H g)| ≤ L*dotQ g g) :
    let t := safeCauchyScale radius L g
    t*dotQ g g/2 ≤ -quadraticModel g (hvpQ H) (safeCauchyStep radius L g) ∧
      -quadraticModel g (hvpQ H) (safeCauchyStep radius L g) ≤ 3*t*dotQ g g/2 := by
  dsimp only
  let t := safeCauchyScale radius L g
  let a := dotQ g g
  let b := dotQ g (hvpQ H g)
  have ht : 0 < t := safe_cauchy_scale_positive radius L g hr hL
  have htl : t*L ≤ 1 := safe_cauchy_scaled_curvature radius L g hr hL
  have ha : 0 ≤ a := dot_q_self_nonneg _
  have hb : -L*a ≤ b ∧ b ≤ L*a := by simpa [a,b,neg_mul] using abs_le.mp hH
  have h1 := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_right htl (show 0 ≤ t*a by positivity)
  unfold safeCauchyStep quadraticModel
  rw [hvp_q_scale,dot_q_scale_right,dot_q_scale_right,dot_q_comm (qscale (-t) g),dot_q_scale_right,dot_q_comm (hvpQ H g) g]
  change t*a/2 ≤ -((-t)*a+(-t)*((-t)*b)/2) ∧ -((-t)*a+(-t)*((-t)*b)/2) ≤ 3*t*a/2
  constructor <;> nlinarith only [h1,h2,h3]

/-- The conservative Cauchy candidate is accepted in exact arithmetic
for any eta <= 1/3 under the standard smooth upper-model inequality.
The numerical acceptance checker still requires sound enclosures. -/
theorem cauchy_exact_acceptance {d : Nat} (radius L eta : ℚ) (g : QPoint d) (H : Fin d → Fin d → ℚ)
    (old new : ℚ) (hr : 0 < radius) (hL : 0 ≤ L) (he : 0 < eta) (he3 : eta ≤ 1/3)
    (hg : 0 < dotQ g g) (hH : |dotQ g (hvpQ H g)| ≤ L*dotQ g g)
    (hupper : new ≤ old - safeCauchyScale radius L g*dotQ g g +
      L*(safeCauchyScale radius L g)^2*dotQ g g/2) :
    trustCertificate radius eta (squaredNormQ (safeCauchyStep radius L g))
      (RatInterval.point (-quadraticModel g (hvpQ H) (safeCauchyStep radius L g)))
      (RatInterval.point old) (RatInterval.point new) = true := by
  let t := safeCauchyScale radius L g
  let a := dotQ g g
  let m := -quadraticModel g (hvpQ H) (safeCauchyStep radius L g)
  have ht : 0 < t := safe_cauchy_scale_positive radius L g hr hL
  have htl : t*L ≤ 1 := safe_cauchy_scaled_curvature radius L g hr hL
  have hm : t*a/2 ≤ m ∧ m ≤ 3*t*a/2 := cauchy_model_decrease_bounds radius L g H hr hL hH
  have hmpos : 0 < m := (show 0 < t*a/2 by positivity).trans_le hm.1
  have hmul := mul_le_mul_of_nonneg_right htl (show 0 ≤ t*a by positivity)
  have hactual : t*a/2 ≤ old-new := by change new ≤ old-t*a+L*t^2*a/2 at hupper; nlinarith only [hupper,hmul]
  have hratio : eta*m ≤ old-new := by
    have h1 := mul_le_mul_of_nonneg_left hm.2 he.le
    have h2 := mul_le_mul_of_nonneg_right he3 (show 0 ≤ 3*t*a/2 by positivity)
    nlinarith only [h1,h2,hactual]
  unfold trustCertificate
  apply decide_eq_true
  refine ⟨hr,he,by linarith,squared_norm_nonneg _,safe_cauchy_feasible radius L g hr hL,hmpos,?_⟩
  simpa [RatInterval.point,RatInterval.mul,RatInterval.sub,RatInterval.add,RatInterval.neg,m,add_comm] using hratio

/-- Enforce quantitative true objective decrease, in addition to the
trust-region ratio check. This permits finite-run stationarity guarantees
without assuming that every attempted CG or L-BFGS direction is valid. -/
def quantitativeTrustCheck (radius eta rate normSq : ℚ) (gradSq predicted old new : RatInterval) : Bool :=
  trustCertificate radius eta normSq predicted old new &&
    decide (0 < rate ∧ rate*gradSq.hi ≤ (old.sub new).lo)

theorem quantitative_trust_sound (radius eta rate normSq : ℚ) (gradSq predicted old new : RatInterval)
    (g2 m f f' : ℝ) (hg : Contains gradSq.real g2) (hm : Contains predicted.real m)
    (hf : Contains old.real f) (hf' : Contains new.real f')
    (h : quantitativeTrustCheck radius eta rate normSq gradSq predicted old new = true) :
    normSq ≤ radius^2 ∧ f' < f ∧ (rate : ℝ)*g2 ≤ f-f' := by
  have hh : trustCertificate radius eta normSq predicted old new = true ∧
      decide (0 < rate ∧ rate*gradSq.hi ≤ (old.sub new).lo) = true := by simpa [quantitativeTrustCheck] using h
  have hc := trust_certificate_sound radius eta normSq predicted old new m f f' hm hf hf' hh.1
  have hq : 0 < rate ∧ rate*gradSq.hi ≤ (old.sub new).lo := of_decide_eq_true hh.2
  have hp : (0 : ℝ) ≤ rate := by exact_mod_cast hq.1.le
  have hb : (rate : ℝ)*(gradSq.hi : ℝ) ≤ ((old.sub new).lo : ℝ) := by exact_mod_cast hq.2
  exact ⟨hc.1,hc.2.2.2,(mul_le_mul_of_nonneg_left hg.2 hp).trans (hb.trans (rat_sub_sound _ _ _ _ hf hf').1)⟩

def quantitativeTrustSearch {d : Nat} (radius eta rate : ℚ) (eval model : QPoint d → RatInterval)
    (gradSq : RatInterval) (x : QPoint d) : List (QPoint d) → Option (QPoint d)
  | [] => none
  | s::ss => if quantitativeTrustCheck radius eta rate (squaredNormQ s) gradSq (model s) (eval x) (eval (move x s 1))
      then some s else quantitativeTrustSearch radius eta rate eval model gradSq x ss

theorem quantitative_search_member {d : Nat} (radius eta rate : ℚ) (eval model : QPoint d → RatInterval)
    (gradSq : RatInterval) (x : QPoint d) (ss : List (QPoint d)) (s : QPoint d)
    (h : quantitativeTrustSearch radius eta rate eval model gradSq x ss = some s) :
    s ∈ ss ∧ quantitativeTrustCheck radius eta rate (squaredNormQ s) gradSq (model s) (eval x) (eval (move x s 1)) = true := by
  induction ss with
  | nil => simp [quantitativeTrustSearch] at h
  | cons a as ih =>
    by_cases ha : quantitativeTrustCheck radius eta rate (squaredNormQ a) gradSq (model a) (eval x) (eval (move x a 1)) = true
    · have he : a = s := by simpa [quantitativeTrustSearch,ha] using h
      subst s; exact ⟨List.mem_cons_self,ha⟩
    · have ht : quantitativeTrustSearch radius eta rate eval model gradSq x as = some s := by simpa [quantitativeTrustSearch,ha] using h
      exact ⟨List.mem_cons_of_mem _ (ih ht).1,(ih ht).2⟩

inductive TrustResult (d : Nat) where
  | progress : QPoint d → TrustResult d
  | stationary : TrustResult d
  | unresolved : TrustResult d

/-- An executable outer Newton-CG iteration. All approximate gradient
and Hessian-vector directions are only candidates; exact-meaning interval
checks certify the actual objective descent and quantitative gain. -/
def trustNewtonStep {d : Nat} (p bits inner : Nat) (radius tol eta rate L : ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d) (x : QPoint d) : TrustResult d :=
  let gb := grad x
  if stationary gb tol then .stationary else
    let g : QPoint d := fun i => (gb i).midpoint
    let cg := (cgRun radius tol bits g (H x) inner (cgInit g)).state.step
    let fallback := safeCauchyStep radius L g
    match quantitativeTrustSearch radius eta rate eval (model x) (vectorDot p gb gb) x [cg,fallback] with
    | none => .unresolved
    | some s => .progress (move x s 1)

theorem trust_newton_progress {d : Nat} (p bits inner : Nat) (radius tol eta rate L : ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (f : RVec d → ℝ) (g : QPoint d → RVec d) (m : QPoint d → QPoint d → ℝ) (x out : QPoint d)
    (hf : ∀ q, Contains (eval q).real (f (asReal q))) (hg : ∀ q, boxVectorContains (grad q) (g q))
    (hm : ∀ q s, Contains (model q s).real (m q s))
    (h : trustNewtonStep p bits inner radius tol eta rate L eval grad model H x = .progress out) :
    f (asReal out) < f (asReal x) ∧ (rate : ℝ)*dotR (g x) (g x) ≤ f (asReal x)-f (asReal out) := by
  unfold trustNewtonStep at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hstat
    let cg := (cgRun radius tol bits (fun i => (grad x i).midpoint) (H x) inner (cgInit (fun i => (grad x i).midpoint))).state.step
    let fallback := safeCauchyStep radius L (fun i => (grad x i).midpoint)
    change (match quantitativeTrustSearch radius eta rate eval (model x) (vectorDot p (grad x) (grad x)) x [cg,fallback] with
      | none => TrustResult.unresolved | some s => TrustResult.progress (move x s 1)) = TrustResult.progress out at h
    cases ht : quantitativeTrustSearch radius eta rate eval (model x) (vectorDot p (grad x) (grad x)) x [cg,fallback] with
    | none => simp [ht] at h
    | some s =>
      rw [ht] at h
      cases h
      have hs := quantitative_search_member radius eta rate eval (model x) _ x [cg,fallback] s ht
      have hcert := quantitative_trust_sound radius eta rate (squaredNormQ s) _ _ _ _ _ _ _ _
        (vector_dot_sound p _ _ _ _ (hg x) (hg x)) (hm x s) (hf x) (hf (move x s 1)) hs.2
      exact hcert.2

/-- Finite-run stationarity bound for any algorithm that certifies
sufficient decrease. This applies to Newton-CG and any safeguarded
quasi-Newton primary direction. It does not assert unresolved iterations
will succeed. -/
theorem sufficient_decrease_budget (F G : Nat → ℝ) (rate lower : ℝ) (n : Nat)
    (hr : 0 < rate) (hF : ∀ k, lower ≤ F k)
    (hstep : ∀ k < n, rate*G k ≤ F k-F (k+1)) :
    rate*(∑ k ∈ Finset.range n,G k) ≤ F 0-lower := by
  have hsum : rate*(∑ k ∈ Finset.range n,G k) ≤ F 0-F n := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ Finset.range n,(F k-F (k+1)) := Finset.sum_le_sum (fun k hk => hstep k (Finset.mem_range.mp hk))
      _ = _ := by
        clear hstep
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  exact hsum.trans (sub_le_sub_left (hF n) _)

theorem sufficient_decrease_stationarity (F G : Nat → ℝ) (rate lower tolSq : ℝ) (n : Nat)
    (hr : 0 < rate) (hF : ∀ k, lower ≤ F k)
    (hstep : ∀ k < n, rate*G k ≤ F k-F (k+1))
    (hbudget : F 0-lower < rate*(n:ℝ)*tolSq) : ∃ k < n,G k < tolSq := by
  by_contra hn
  push_neg at hn
  have hs : (n:ℝ)*tolSq ≤ ∑ k ∈ Finset.range n,G k := by
    calc
      _ = ∑ _k ∈ Finset.range n,tolSq := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k hk => hn k (Finset.mem_range.mp hk))
  have hb := sufficient_decrease_budget F G rate lower n hr hF hstep
  have hh := mul_le_mul_of_nonneg_left hs hr.le
  nlinarith only [hb,hh,hbudget]

theorem trust_newton_stationary {d : Nat} (p bits inner : Nat) (radius tol eta rate L : ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (x : QPoint d) (g : RVec d) (hg : boxVectorContains (grad x) g)
    (h : trustNewtonStep p bits inner radius tol eta rate L eval grad model H x = .stationary) :
    ∀ i, |g i| ≤ (tol : ℝ) := by
  unfold trustNewtonStep at h
  dsimp only at h
  split at h
  · exact stationary_sound _ _ _ hg ‹_›
  · split at h <;> contradiction

/-- Direct finite accepted-run guarantee for the actual outer algorithm.
No guarantee of progress is inferred merely from finite solver fuel. -/
theorem trust_newton_run_stationarity {d : Nat} (p bits inner : Nat) (radius tol eta rate L : ℚ)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d)
    (model : QPoint d → QPoint d → RatInterval) (H : QPoint d → QPoint d → QPoint d)
    (f : RVec d → ℝ) (g : QPoint d → RVec d) (m : QPoint d → QPoint d → ℝ)
    (x : Nat → QPoint d) (n : Nat) (lower tolSq : ℝ) (hr : 0 < rate)
    (hf : ∀ q, Contains (eval q).real (f (asReal q))) (hg : ∀ q, boxVectorContains (grad q) (g q))
    (hm : ∀ q s, Contains (model q s).real (m q s)) (hl : ∀ q, lower ≤ f (asReal q))
    (hstep : ∀ k < n, trustNewtonStep p bits inner radius tol eta rate L eval grad model H (x k) = .progress (x (k+1)))
    (hbudget : f (asReal (x 0))-lower < (rate : ℝ)*(n:ℝ)*tolSq) :
    ∃ k < n, dotR (g (x k)) (g (x k)) < tolSq := by
  exact sufficient_decrease_stationarity (fun k => f (asReal (x k))) (fun k => dotR (g (x k)) (g (x k)))
    rate lower tolSq n (by exact_mod_cast hr) (fun k => hl (x k))
    (fun k hk => (trust_newton_progress p bits inner radius tol eta rate L eval grad model H f g m (x k) (x (k+1)) hf hg hm (hstep k hk)).2) hbudget

end AxiomInfer.Optimization

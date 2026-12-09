import AxiomInfer.Optimization.Descent
import AxiomInfer.Numerics.RationalInterval

set_option autoImplicit false

namespace AxiomInfer.Optimization

open AxiomInfer.Numerics

/-- The caller supplies objective and slope enclosures for one fixed
candidate. The line search never claims a descent step on an ambiguous
Armijo test. -/
def armijoThreshold (old slope : RatInterval) (c step : ℚ) : RatInterval :=
  old.add ((RatInterval.point (c*step)).mul slope)

def certifiedArmijo (old new slope : RatInterval) (c step : ℚ) : Bool :=
  decide (0 < step ∧ 0 < c ∧ slope.hi < 0 ∧ new.hi ≤ (armijoThreshold old slope c step).lo)

theorem armijo_threshold_sound (old slope : RatInterval) (c step : ℚ) (f g : ℝ)
    (hf : Contains old.real f) (hg : Contains slope.real g) :
    Contains (armijoThreshold old slope c step).real (f+(c : ℝ)*(step : ℝ)*g) := by
  have hp := rat_point_sound (c*step)
  push_cast at hp
  exact rat_add_sound _ _ _ _ hf (rat_mul_sound _ _ _ _ hp hg)

theorem certified_armijo_sound (old new slope : RatInterval) (c step : ℚ) (f f' g : ℝ)
    (hf : Contains old.real f) (hf' : Contains new.real f') (hg : Contains slope.real g)
    (h : certifiedArmijo old new slope c step = true) :
    0 < (step : ℝ) ∧ 0 < (c : ℝ) ∧ g < 0 ∧ f' ≤ f+(c : ℝ)*(step : ℝ)*g := by
  have hs : 0 < step ∧ 0 < c ∧ slope.hi < 0 ∧ new.hi ≤ (armijoThreshold old slope c step).lo := of_decide_eq_true h
  have hg' : (slope.hi : ℝ) < 0 := by exact_mod_cast hs.2.2.1
  have ht : (new.hi : ℝ) ≤ ((armijoThreshold old slope c step).lo : ℝ) := by exact_mod_cast hs.2.2.2
  exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2.1, lt_of_le_of_lt hg.2 hg',
    le_trans hf'.2 (le_trans ht (armijo_threshold_sound old slope c step f g hf hg).1)⟩

theorem certified_armijo_descent (old new slope : RatInterval) (c step : ℚ) (f f' g : ℝ)
    (hf : Contains old.real f) (hf' : Contains new.real f') (hg : Contains slope.real g)
    (h : certifiedArmijo old new slope c step = true) : f' < f := by
  obtain ⟨hs,hc,hd,ha⟩ := certified_armijo_sound old new slope c step f f' g hf hf' hg h
  exact armijo_strict_descent hs hc hd ha

/-- Finite backtracking candidate list. Exhaustion is distinct from
convergence: unresolved candidates cannot certify stationarity. -/
def backtrack : ℚ → ℚ → Nat → List ℚ
  | _, _, 0 => []
  | start, ratio, n+1 => start :: backtrack (start*ratio) ratio n

theorem backtrack_length (start ratio : ℚ) (n : Nat) : (backtrack start ratio n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [backtrack, ih]

def searchArmijo (old slope : RatInterval) (c : ℚ) (eval : ℚ → RatInterval) : List ℚ → Option ℚ
  | [] => none
  | s::ss => if certifiedArmijo old (eval s) slope c s then some s else searchArmijo old slope c eval ss

theorem search_armijo_member (old slope : RatInterval) (c : ℚ) (eval : ℚ → RatInterval)
    (ss : List ℚ) (s : ℚ) (h : searchArmijo old slope c eval ss = some s) :
    s ∈ ss ∧ certifiedArmijo old (eval s) slope c s = true := by
  induction ss with
  | nil => simp [searchArmijo] at h
  | cons a as ih =>
    by_cases ha : certifiedArmijo old (eval a) slope c a = true
    · have he : a = s := by simpa [searchArmijo, ha] using h
      subst s
      exact ⟨List.mem_cons_self,ha⟩
    · have hh : searchArmijo old slope c eval as = some s := by simpa [searchArmijo, ha] using h
      exact ⟨List.mem_cons_of_mem _ (ih hh).1,(ih hh).2⟩

theorem search_armijo_descent (old slope : RatInterval) (c : ℚ) (eval : ℚ → RatInterval)
    (f : ℚ → ℝ) (base g : ℝ) (ss : List ℚ) (s : ℚ)
    (hf : Contains old.real base) (hg : Contains slope.real g)
    (he : ∀ t, Contains (eval t).real (f t)) (h : searchArmijo old slope c eval ss = some s) : f s < base :=
  certified_armijo_descent _ _ _ _ _ _ _ _ hf (he s) hg (search_armijo_member old slope c eval ss s h).2

/-- A non-asymptotic progress certificate for descent sequences. This
is not an unconditional convergence rate for L-BFGS or Newton-CG. -/
theorem descent_telescopes (f decrease : Nat → ℝ) (n : Nat)
    (h : ∀ k, f (k+1) ≤ f k - decrease k) :
    (∑ k ∈ Finset.range n, decrease k) ≤ f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith [h n]

theorem descent_budget (f decrease : Nat → ℝ) (n : Nat) (lower : ℝ)
    (h : ∀ k, f (k+1) ≤ f k - decrease k) (hl : lower ≤ f n) :
    (∑ k ∈ Finset.range n, decrease k) ≤ f 0 - lower :=
  le_trans (descent_telescopes f decrease n h) (sub_le_sub_left hl _)

end AxiomInfer.Optimization

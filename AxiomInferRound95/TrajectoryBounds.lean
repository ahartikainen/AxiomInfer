import AxIProofs.Bank3HmcScalarLeapfrogError
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
namespace AxiomInfer.L4Campaign.Round95
open scoped BigOperators Topology NNReal
open Filter

/-- Exact, executable error propagation. The coefficients are bounds on
Lipschitz growth and local error, not claims about a native FP operation. -/
def affineBudget {R : Type*} [Semiring R] (rho err initial : R) : Nat → R
  | 0 => initial
  | n+1 => rho*affineBudget rho err initial n+err

theorem affine_budget_bound (rho err initial : ℝ) (e : Nat → ℝ)
    (hr : 0 ≤ rho) (h0 : e 0 ≤ initial)
    (hs : ∀ n, e (n+1) ≤ rho*e n+err) (n : Nat) :
    e n ≤ affineBudget rho err initial n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [affineBudget]
    exact (hs n).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr) le_rfl)

theorem affine_budget_nonnegative (rho err initial : ℝ)
    (hr : 0 ≤ rho) (he : 0 ≤ err) (hi : 0 ≤ initial) (n : Nat) :
    0 ≤ affineBudget rho err initial n := by
  induction n with
  | zero => exact hi
  | succ n ih => exact add_nonneg (mul_nonneg hr ih) he

theorem affine_budget_formula (rho floor initial : ℝ) (n : Nat) :
    affineBudget rho ((1-rho)*floor) initial n = rho^n*initial+(1-rho^n)*floor := by
  induction n with
  | zero => simp [affineBudget]
  | succ n ih => rw [affineBudget,ih,pow_succ]; ring

theorem affine_budget_contracting (rho err initial : ℝ) (hr : rho < 1) (n : Nat) :
    affineBudget rho err initial n = rho^n*initial+(1-rho^n)*(err/(1-rho)) := by
  have hn : 1-rho ≠ 0 := (sub_ne_zero.mpr (ne_of_gt hr))
  have he : (1-rho)*(err/(1-rho)) = err := by field_simp
  simpa only [he] using affine_budget_formula rho (err/(1-rho)) initial n

theorem affine_budget_error_floor (rho err initial : ℝ) (hr : 0 ≤ rho) (hr1 : rho < 1)
    (he : 0 ≤ err) (n : Nat) :
    affineBudget rho err initial n ≤ rho^n*initial+err/(1-rho) := by
  rw [affine_budget_contracting rho err initial hr1]
  have hf : 0 ≤ err/(1-rho) := div_nonneg he (sub_nonneg.mpr hr1.le)
  exact add_le_add le_rfl (by nlinarith only [mul_nonneg (pow_nonneg hr n) hf])

/-- Time-varying errors are intentionally data, rather than a fixed
unproved bound for every step. -/
def varyingBudget {R : Type*} [Semiring R] (rho initial : R) (localError : Nat → R) : Nat → R
  | 0 => initial
  | n+1 => rho*varyingBudget rho initial localError n+localError n

theorem varying_budget_bound (rho initial : ℝ) (localError e : Nat → ℝ)
    (hr : 0 ≤ rho) (h0 : e 0 ≤ initial)
    (hs : ∀ n, e (n+1) ≤ rho*e n+localError n) (n : Nat) :
    e n ≤ varyingBudget rho initial localError n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [varyingBudget]
    exact (hs n).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr) le_rfl)

theorem varying_budget_monotone (rho x y : ℝ) (e f : Nat → ℝ)
    (hr : 0 ≤ rho) (h0 : x ≤ y) (hf : ∀ n, e n ≤ f n) (n : Nat) :
    varyingBudget rho x e n ≤ varyingBudget rho y f n := by
  apply varying_budget_bound rho y f (varyingBudget rho x e) hr h0 _ n
  intro k
  rw [varyingBudget]
  exact add_le_add le_rfl (hf k)

/-- The state-space trajectory, not only a scalar recurrence. The two
trajectories must use the same logical inputs; this is a pathwise bound. -/
theorem inexact_metric_trajectory {X : Type*} [PseudoMetricSpace X]
    (exactStep approxStep : Nat → X → X) (x y : Nat → X)
    (rho initial : ℝ) (err : Nat → ℝ) (hr : 0 ≤ rho)
    (hx : ∀ n, x (n+1) = exactStep n (x n))
    (hy : ∀ n, y (n+1) = approxStep n (y n))
    (hl : ∀ n u v, dist (exactStep n u) (exactStep n v) ≤ rho*dist u v)
    (he : ∀ n u, dist (approxStep n u) (exactStep n u) ≤ err n)
    (h0 : dist (y 0) (x 0) ≤ initial) (n : Nat) :
    dist (y n) (x n) ≤ varyingBudget rho initial err n := by
  apply varying_budget_bound rho initial err (fun k => dist (y k) (x k)) hr h0 _ n
  intro k
  rw [hy,hx]
  exact (dist_triangle _ (exactStep k (y k)) _).trans (by
    simpa only [add_comm] using add_le_add (he k (y k)) (hl k (y k) (x k)))

/-- Inexact fixed-point iterates on an admitted invariant domain (the
space may be the subtype of a certified closed box). The exact map is
contracting; the approximate implementation is allowed biased errors. -/
theorem inexact_fixed_point_path {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (F : X → X) (k : ℝ≥0) (hF : ContractingWith k F)
    (approx : Nat → X → X) (y : Nat → X) (initial : ℝ) (err : Nat → ℝ)
    (hy : ∀ n, y (n+1) = approx n (y n))
    (he : ∀ n u, dist (approx n u) (F u) ≤ err n)
    (h0 : dist (y 0) (ContractingWith.fixedPoint F hF) ≤ initial) (n : Nat) :
    dist (y n) (ContractingWith.fixedPoint F hF) ≤ varyingBudget (k : ℝ) initial err n := by
  apply inexact_metric_trajectory (fun _ => F) approx
    (fun _ => ContractingWith.fixedPoint F hF) y (k : ℝ) initial err k.coe_nonneg _ hy _ he h0 n
  · intro j
    exact hF.fixedPoint_isFixedPt.symm
  · intro j u v
    exact hF.dist_le_mul u v

/-- Propagate separate position and momentum error budgets through the
actual kick/drift/kick ordering. This avoids treating a momentum error as
if it affected only the next full trajectory. -/
def phaseBudget {R : Type*} [Semiring R] (Lg Lv eg ev : R) (b : R × R) : R × R :=
  let p1 := b.2+eg+Lg*b.1
  let q1 := b.1+ev+Lv*p1
  (q1,p1+eg+Lg*q1)

def phaseBudgets {R : Type*} [Semiring R] (Lg Lv eg ev : R) (b : R × R) : Nat → R × R
  | 0 => b
  | n+1 => phaseBudget Lg Lv eg ev (phaseBudgets Lg Lv eg ev b n)

theorem hmc_integrate_error (g gHat v vHat : ℝ → ℝ) (z zHat : AxiomInfer.HMC.Phase ℝ)
    (Lg Lv eg ev eq ep : ℝ) (hg : 0 ≤ Lg) (hv : 0 ≤ Lv)
    (hq : |zHat.1-z.1| ≤ eq) (hp : |zHat.2-z.2| ≤ ep)
    (hG : ∀ x y, |g x-g y| ≤ Lg*|x-y|) (hV : ∀ x y, |v x-v y| ≤ Lv*|x-y|)
    (ha : ∀ x, |gHat x-g x| ≤ eg) (hb : ∀ x, |vHat x-v x| ≤ ev) (n : Nat) :
    let b := phaseBudgets Lg Lv eg ev (eq,ep) n
    |(AxiomInfer.HMC.integrate gHat vHat n zHat).1-(AxiomInfer.HMC.integrate g v n z).1| ≤ b.1 ∧
    |(AxiomInfer.HMC.integrate gHat vHat n zHat).2-(AxiomInfer.HMC.integrate g v n z).2| ≤ b.2 := by
  induction n with
  | zero => exact ⟨hq,hp⟩
  | succ n ih =>
    dsimp only [phaseBudgets,AxiomInfer.HMC.integrate,phaseBudget] at ih ⊢
    exact AxiomInfer.Bank3.bank3_hmc_scalar_leapfrog_error g gHat v vHat _ _ Lg Lv eg ev _ _
      hg hv ih.1 ih.2 hG hV ha hb

theorem hmc_budget_nonnegative (Lg Lv eg ev eq ep : ℝ)
    (hLg : 0 ≤ Lg) (hLv : 0 ≤ Lv) (heg : 0 ≤ eg) (hev : 0 ≤ ev)
    (heq : 0 ≤ eq) (hep : 0 ≤ ep) (n : Nat) :
    0 ≤ (phaseBudgets Lg Lv eg ev (eq,ep) n).1 ∧ 0 ≤ (phaseBudgets Lg Lv eg ev (eq,ep) n).2 := by
  induction n with
  | zero => exact ⟨heq,hep⟩
  | succ n ih =>
    dsimp only [phaseBudgets,phaseBudget]
    obtain ⟨hq,hp⟩ := ih
    have hp1 := add_nonneg (add_nonneg hp heg) (mul_nonneg hLg hq)
    have hq1 := add_nonneg (add_nonneg hq hev) (mul_nonneg hLv hp1)
    exact ⟨hq1,add_nonneg (add_nonneg hp1 heg) (mul_nonneg hLg hq1)⟩

/-- A deterministic descent budget with numerical penalties. The
sequence can be an accepted optimizer trajectory; the step assumption
must be established by the actual line search/trust certificate. -/
theorem stationarity_prefix (objective gain cost : Nat → ℝ) (lower : ℝ)
    (hl : ∀ n, lower ≤ objective n)
    (hs : ∀ n, gain n ≤ objective n-objective (n+1)+cost n) (N : Nat) :
    (∑ k ∈ Finset.range N,gain k) ≤ objective 0-lower+∑ k ∈ Finset.range N,cost k := by
  have ht : ∀ n, (∑ k ∈ Finset.range n,gain k) ≤ objective 0-objective n+∑ k ∈ Finset.range n,cost k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith [hs n]
  linarith [ht N,hl N]

theorem stationarity_summable (objective gain cost : Nat → ℝ) (lower totalCost : ℝ)
    (hl : ∀ n, lower ≤ objective n) (hg : ∀ n, 0 ≤ gain n)
    (hs : ∀ n, gain n ≤ objective n-objective (n+1)+cost n)
    (hc : ∀ N, (∑ k ∈ Finset.range N,cost k) ≤ totalCost) : Summable gain := by
  apply summable_of_sum_range_le hg (c := objective 0-lower+totalCost)
  intro N
  linarith [stationarity_prefix objective gain cost lower hl hs N,hc N]

theorem stationarity_vanishes (objective residual cost : Nat → ℝ) (lower totalCost c : ℝ)
    (hl : ∀ n, lower ≤ objective n) (hr : ∀ n, 0 ≤ residual n) (hc : 0 < c)
    (hs : ∀ n, c*residual n ≤ objective n-objective (n+1)+cost n)
    (hcost : ∀ N, (∑ k ∈ Finset.range N,cost k) ≤ totalCost) :
    Tendsto residual atTop (𝓝 0) := by
  have h := stationarity_summable objective (fun n => c*residual n) cost lower totalCost hl
    (fun n => mul_nonneg hc.le (hr n)) hs hcost
  have h' := h.tendsto_atTop_zero
  have ht : Tendsto (fun _ : Nat => c⁻¹) atTop (𝓝 (c⁻¹)) := tendsto_const_nhds
  have he := ht.mul h'
  simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul,mul_zero] using he

end AxiomInfer.L4Campaign.Round95

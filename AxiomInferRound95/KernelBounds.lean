import AxiomInferRound95.TrajectoryBounds
import AxIProofs.Bank3FinitePerturbedStep
import AxIProofs.Bank3FiniteObservableError
import AxIProofs.Bank2FinitePushMass

set_option autoImplicit false
namespace AxiomInfer.L4Campaign.Round95
open scoped BigOperators Topology
open AxiomInfer.Finite AxiomInfer.Bank3

/-- Actual evolution of a finite probability vector under an ordered
sequence of Markov kernels. This is not a continuous-state MH theorem. -/
noncomputable def evolve {X : Type*} [Fintype X] (K : Nat → Kernel X) (p : X → ℝ) : Nat → X → ℝ
  | 0 => p
  | n+1 => fun y => ∑ x, evolve K p n x * (K n).mass x y

theorem evolve_nonnegative {X : Type*} [Fintype X] (K : Nat → Kernel X) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (n : Nat) : ∀ x, 0 ≤ evolve K p n x := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro x
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (ih y) ((K n).nonneg y x))

theorem evolve_mass {X : Type*} [Fintype X] (K : Nat → Kernel X) (p : X → ℝ) (n : Nat) :
    (∑ x, evolve K p n x) = ∑ x, p x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [evolve]
    rw [bank2_finite_push_mass,ih]

theorem evolve_invariant {X : Type*} [Fintype X] (K : Nat → Kernel X) (p : X → ℝ)
    (h : ∀ n, Invariant p (K n)) (n : Nat) : evolve K p n = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    simp only [evolve,ih]
    exact h n y

/-- Every approximate transition may have a different error bound. The
ideal kernels share a uniform minorization coefficient, and are compared
unconditionally, not after conditioning on successful numerical paths. -/
theorem finite_path_perturbation {X : Type*} [Fintype X] (K L R : Nat → Kernel X)
    (a initial : ℝ) (nu : Nat → X → ℝ) (p q : X → ℝ) (err : Nat → ℝ)
    (ha : a ≤ 1) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x,p x = 1) (hq : ∑ x,q x = 1)
    (hk : ∀ n x y, (K n).mass x y = a*nu n y+(1-a)*(R n).mass x y)
    (he : ∀ n x, (∑ y, |(L n).mass x y-(K n).mass x y|) ≤ err n)
    (h0 : (∑ x, |p x-q x|) ≤ initial) (n : Nat) :
    (∑ x, |evolve L p n x-evolve K q n x|) ≤ varyingBudget (1-a) initial err n := by
  apply varying_budget_bound (1-a) initial err
    (fun n => ∑ x, |evolve L p n x-evolve K q n x|) (sub_nonneg.mpr ha) h0 _ n
  intro k
  simp only [evolve]
  have hs := bank3_finite_perturbed_step (K k) (L k) (R k) a (err k) (nu k)
    (evolve L p k) (evolve K q k) ha (evolve_nonnegative L p hp k)
    (by rw [evolve_mass,hm]) (by rw [evolve_mass,hq]) (hk k) (he k)
  simpa only [add_comm] using hs

theorem finite_path_observable {X : Type*} [Fintype X] (K L R : Nat → Kernel X)
    (a initial C : ℝ) (nu : Nat → X → ℝ) (p q f : X → ℝ) (err : Nat → ℝ)
    (ha : a ≤ 1) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x,p x = 1) (hq : ∑ x,q x = 1)
    (hk : ∀ n x y, (K n).mass x y = a*nu n y+(1-a)*(R n).mass x y)
    (he : ∀ n x, (∑ y, |(L n).mass x y-(K n).mass x y|) ≤ err n)
    (h0 : (∑ x, |p x-q x|) ≤ initial) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (n : Nat) :
    |(∑ x,evolve L p n x*f x)-(∑ x,evolve K q n x*f x)| ≤ C*varyingBudget (1-a) initial err n := by
  exact (bank3_finite_observable_error (evolve L p n) (evolve K q n) f C hf).trans
    (mul_le_mul_of_nonneg_left (finite_path_perturbation K L R a initial nu p q err ha hp hm hq hk he h0 n) hC)

/-- A common exact finite invariant law is unique under strictly positive
minorization. The argument does not assert that a real sampler satisfies
that assumption. -/
theorem finite_invariant_unique {X : Type*} [Fintype X] (K R : Kernel X)
    (a : ℝ) (nu p q : X → ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hm : ∑ x,p x = ∑ x,q x)
    (hk : ∀ x y, K.mass x y = a*nu y+(1-a)*R.mass x y)
    (hp : Invariant p K) (hq : Invariant q K) : p = q := by
  have h := bank3_finite_minorization_distance K R a nu p q ha1 hm hk
  change (∀ y, (∑ x, p x*K.mass x y) = p y) at hp
  change (∀ y, (∑ x, q x*K.mass x y) = q y) at hq
  simp_rw [hp,hq] at h
  have hn : 0 ≤ ∑ x, |p x-q x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hz : (∑ x, |p x-q x|) = 0 := by
    by_contra hnz
    have hpos : 0 < ∑ x, |p x-q x| := lt_of_le_of_ne hn (Ne.symm hnz)
    have hp := mul_pos ha hpos
    nlinarith only [h,hp]
  funext x
  have hl : |p x-q x| ≤ ∑ y, |p y-q y| := Finset.single_le_sum (f := fun y => |p y-q y|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [hz] at hl
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hl (abs_nonneg _)))

/-- If the sum of step sizes diverges, bounded nonnegative weighted
stationarity budgets imply arbitrarily late small residuals. This is a
liminf statement, not an unjustified assertion of convergence of all
stochastic iterates. -/
theorem weighted_stationarity_frequent (eta residual : Nat → ℝ) (B : ℝ)
    (hη : ∀ n, 0 ≤ eta n) (hr : ∀ n, 0 ≤ residual n)
    (hB : ∀ N, (∑ k ∈ Finset.range N,eta k*residual k) ≤ B)
    (hdiv : ∀ C : ℝ, ∃ N, C < ∑ k ∈ Finset.range N,eta k)
    (start : Nat) (tol : ℝ) (ht : 0 < tol) : ∃ n ≥ start, residual n < tol := by
  by_contra hn
  push Not at hn
  let C := (∑ k ∈ Finset.range start,eta k)+B/tol
  obtain ⟨N,hN⟩ := hdiv C
  have hN' : C < ∑ k ∈ Finset.range (max N start),eta k := hN.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N start)) (fun k _ _ => hη k))
  let M := max N start - start
  have he : max N start = start+M := by dsimp [M]; omega
  rw [he,Finset.sum_range_add] at hN'
  dsimp [C] at hN'
  have ht1 : B < tol*(∑ k ∈ Finset.range M,eta (start+k)) := by
    have hquot : B/tol < ∑ k ∈ Finset.range M,eta (start+k) := by linarith only [hN']
    simpa only [mul_comm tol] using (div_lt_iff₀ ht).mp hquot
  have hsmall : tol*(∑ k ∈ Finset.range M,eta (start+k)) ≤
      ∑ k ∈ Finset.range M,eta (start+k)*residual (start+k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_comm tol]
    exact mul_le_mul_of_nonneg_left (hn (start+k) (by omega)) (hη _)
  have htotal := hB (start+M)
  rw [Finset.sum_range_add] at htotal
  have hprefix : 0 ≤ ∑ k ∈ Finset.range start,eta k*residual k :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hη k) (hr k))
  linarith

end AxiomInfer.L4Campaign.Round95

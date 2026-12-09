import AxiomInfer.Numerics.VectorInterval
import AxiomInfer.Optimization.Descent

set_option autoImplicit false

namespace AxiomInfer.Optimization

open AxiomInfer.Numerics

abbrev RVec (d : Nat) := Fin d → ℝ
abbrev IVec (d : Nat) := Fin d → RatInterval

structure Correction (V : Type*) where
  s : V
  y : V

def boxVectorContains {d : Nat} (a : IVec d) (x : RVec d) : Prop :=
  ∀ i, Contains (a i).real (x i)

def pairContains {d : Nat} (a : Correction (IVec d)) (x : Correction (RVec d)) : Prop :=
  boxVectorContains a.s x.s ∧ boxVectorContains a.y x.y

noncomputable def dotR {d : Nat} (x y : RVec d) : ℝ := ∑ i, x i * y i

theorem dotR_comm {d : Nat} (x y : RVec d) : dotR x y = dotR y x := by
  unfold dotR
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dotR_add_right {d : Nat} (x y z : RVec d) :
    dotR x (fun i => y i+z i) = dotR x y + dotR x z := by
  simp [dotR, mul_add, Finset.sum_add_distrib]

theorem dotR_sub_right {d : Nat} (x y z : RVec d) :
    dotR x (fun i => y i-z i) = dotR x y - dotR x z := by
  simp [dotR, mul_sub, Finset.sum_sub_distrib]

theorem dotR_scale_right {d : Nat} (x y : RVec d) (a : ℝ) :
    dotR x (fun i => a*y i) = a*dotR x y := by
  unfold dotR
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dotR_zero_left {d : Nat} (y : RVec d) : dotR (fun _ => 0) y = 0 := by simp [dotR]

theorem dotR_self_positive {d : Nat} (x : RVec d) (hx : x ≠ 0) : 0 < dotR x x := by
  have he : ∃ i, x i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := he
  unfold dotR
  have hp : 0 < x i * x i := by rw [← pow_two]; exact sq_pos_of_ne_zero hi
  exact lt_of_lt_of_le hp (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))

/-- The actual two-loop algebra expressed recursively, newest pair first.
The recursive call is the inner inverse-Hessian approximation applied to
q - alpha*y. This is equivalent to the two loops by construction. -/
noncomputable def lbfgsReference {d : Nat} (gamma : ℝ) : List (Correction (RVec d)) → RVec d → RVec d
  | [], q => fun i => gamma*q i
  | c::cs, q =>
    let rho := (dotR c.s c.y)⁻¹
    let alpha := rho * dotR c.s q
    let q' : RVec d := fun i => q i-alpha*c.y i
    let r := lbfgsReference gamma cs q'
    let beta := rho * dotR c.y r
    fun i => r i+(alpha-beta)*c.s i

/-- Quadratic form of one inverse BFGS update. -/
theorem bfgs_update_energy {d : Nat} (s y q r : RVec d) (rho : ℝ) :
    dotR q (fun i => r i + (rho*dotR s q-rho*dotR y r)*s i) =
      dotR (fun i => q i-(rho*dotR s q)*y i) r + rho*(dotR s q)^2 := by
  rw [dotR_add_right, dotR_scale_right, dotR_comm (fun i => q i-(rho*dotR s q)*y i) r,
    dotR_sub_right, dotR_scale_right, dotR_comm r q, dotR_comm q s, dotR_comm r y]
  ring

/-- Positive curvature on every retained pair preserves strict positive
quadratic form, starting from a positive scalar inverse Hessian. -/
theorem lbfgs_positive {d : Nat} (gamma : ℝ) (hg : 0 < gamma)
    (cs : List (Correction (RVec d))) (hc : ∀ c ∈ cs, 0 < dotR c.s c.y)
    (q : RVec d) (hq : q ≠ 0) : 0 < dotR q (lbfgsReference gamma cs q) := by
  induction cs generalizing q with
  | nil =>
    rw [lbfgsReference,dotR_scale_right]
    exact mul_pos hg (dotR_self_positive q hq)
  | cons c cs ih =>
    have hp : 0 < dotR c.s c.y := hc c (by simp)
    have hr : 0 < (dotR c.s c.y)⁻¹ := inv_pos.mpr hp
    rw [lbfgsReference,bfgs_update_energy]
    let q' : RVec d := fun i => q i-((dotR c.s c.y)⁻¹*dotR c.s q)*c.y i
    change 0 < dotR q' (lbfgsReference gamma cs q') + (dotR c.s c.y)⁻¹*(dotR c.s q)^2
    by_cases hz : q' = 0
    · have hdot : dotR c.s q ≠ 0 := by
        intro hh
        have he : q' = q := by funext i; simp [q',hh]
        exact hq (he.symm.trans hz)
      rw [hz]
      change 0 < dotR (fun _ => 0) _ + (dotR c.s c.y)⁻¹*(dotR c.s q)^2
      rw [dotR_zero_left,zero_add]
      exact mul_pos hr (sq_pos_of_ne_zero hdot)
    · have hi := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)) q' hz
      exact add_pos_of_pos_of_nonneg hi (mul_nonneg hr.le (sq_nonneg _))

/-- Executable interval AXPY and subtraction, with outward rounding. -/
def boxAxpy {d : Nat} (p : Nat) (a : IVec d) (c : RatInterval) (b : IVec d) : IVec d :=
  fun i => ((a i).add (c.mul (b i))).regrid p

def boxSubAxpy {d : Nat} (p : Nat) (a : IVec d) (c : RatInterval) (b : IVec d) : IVec d :=
  fun i => ((a i).sub (c.mul (b i))).regrid p

theorem box_axpy_sound {d : Nat} (p : Nat) (a b : IVec d) (c : RatInterval)
    (x y : RVec d) (s : ℝ) (hx : boxVectorContains a x) (hy : boxVectorContains b y) (hs : Contains c.real s) :
    boxVectorContains (boxAxpy p a c b) (fun i => x i+s*y i) :=
  fun i => rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ (hx i) (rat_mul_sound _ _ _ _ hs (hy i)))

theorem box_sub_axpy_sound {d : Nat} (p : Nat) (a b : IVec d) (c : RatInterval)
    (x y : RVec d) (s : ℝ) (hx : boxVectorContains a x) (hy : boxVectorContains b y) (hs : Contains c.real s) :
    boxVectorContains (boxSubAxpy p a c b) (fun i => x i-s*y i) :=
  fun i => rat_regrid_sound p _ _ (rat_sub_sound _ _ _ _ (hx i) (rat_mul_sound _ _ _ _ hs (hy i)))

/-- Numerical two-loop recursion. The curvature reciprocal is permitted
only when the entire enclosure is positive. Failure requests refinement
or an explicitly different history policy, never a silently invalid update. -/
def boxLBFGS {d : Nat} (p : Nat) (gamma : RatInterval) : List (Correction (IVec d)) → IVec d → Option (IVec d)
  | [], q => some (fun i => (gamma.mul (q i)).regrid p)
  | c::cs, q => do
    let rho ← (vectorDot p c.s c.y).recipPositive
    let alpha := rho.mul (vectorDot p c.s q)
    let r ← boxLBFGS p gamma cs (boxSubAxpy p q alpha c.y)
    let beta := rho.mul (vectorDot p c.y r)
    return boxAxpy p r (alpha.sub beta) c.s

theorem box_lbfgs_sound {d : Nat} (p : Nat) (gamma : RatInterval) (g : ℝ)
    (hgamma : Contains gamma.real g) (as : List (Correction (IVec d))) (cs : List (Correction (RVec d)))
    (hc : List.Forall₂ pairContains as cs) (q : IVec d) (x : RVec d) (hx : boxVectorContains q x)
    (r : IVec d) (hr : boxLBFGS p gamma as q = some r) :
    boxVectorContains r (lbfgsReference g cs x) := by
  induction hc generalizing q x r with
  | nil =>
    rw [boxLBFGS] at hr
    rw [← Option.some.inj hr]
    intro i
    exact rat_regrid_sound p _ _ (rat_mul_sound _ _ _ _ hgamma (hx i))
  | @cons a c as cs ha hc ih =>
    rw [boxLBFGS] at hr
    cases hρ : (vectorDot p a.s a.y).recipPositive with
    | none => simp [hρ] at hr
    | some rho =>
      have hrho : Contains rho.real (dotR c.s c.y)⁻¹ :=
        rat_recip_positive_sound _ _ _ (vector_dot_sound p _ _ _ _ ha.1 ha.2) hρ
      let alpha := rho.mul (vectorDot p a.s q)
      let α := (dotR c.s c.y)⁻¹*dotR c.s x
      have halpha : Contains alpha.real α :=
        rat_mul_sound _ _ _ _ hrho (vector_dot_sound p _ _ _ _ ha.1 hx)
      have hq := box_sub_axpy_sound p q a.y alpha x c.y α hx ha.2 halpha
      let q' := boxSubAxpy p q alpha a.y
      let x' : RVec d := fun i => x i-α*c.y i
      cases hrec : boxLBFGS p gamma as q' with
      | none => simp [hρ, ← show alpha = rho.mul (vectorDot p a.s q) from rfl, ← show q' = boxSubAxpy p q alpha a.y from rfl, hrec] at hr
      | some r' =>
        have hrr : boxVectorContains r' (lbfgsReference g cs x') := ih q' x' hq r' hrec
        have hbeta := rat_mul_sound rho (vectorDot p a.y r') _ _ hrho
          (vector_dot_sound p _ _ _ _ ha.2 hrr)
        have heq : r = boxAxpy p r' (alpha.sub (rho.mul (vectorDot p a.y r'))) a.s := by
          have hh : some (boxAxpy p r' (alpha.sub (rho.mul (vectorDot p a.y r'))) a.s) = some r := by
            simpa [hρ, ← show alpha = rho.mul (vectorDot p a.s q) from rfl, ← show q' = boxSubAxpy p q alpha a.y from rfl, hrec] using hr
          exact (Option.some.inj hh).symm
        rw [heq]
        exact box_axpy_sound p _ _ _ _ _ _ hrr ha.1 (rat_sub_sound _ _ _ _ halpha hbeta)

end AxiomInfer.Optimization

import AxiomInfer.MCMC.Metropolis
import AxiomInfer.Probability.RealCategorical
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
namespace AxiomInfer.Finite

open AxiomInfer.Numerics AxiomInfer.Probability

/-- Cross-multiplied acceptance decision avoids a potentially ill-conditioned
quotient of forward and reverse probability fluxes. The ideal comparison
is strict, with u in [0,1); the zero-forward convention matches acceptance. -/
def checkedFlux (a b u : RatInterval) : Option Bool :=
  if a.hi ≤ 0 then some false
  else if 0 < a.lo then
    let r := u.mul a
    if r.hi < b.lo then some true
    else if b.hi ≤ r.lo then some false
    else none
  else none

theorem checked_flux_sound (a b u : RatInterval) (x y r : ℝ)
    (ha : Contains a.real x) (hb : Contains b.real y) (hu : Contains u.real r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r ∧ r < 1)
    (out : Bool) (ho : checkedFlux a b u = some out) :
    out = decide (r < acceptance x y) := by
  unfold checkedFlux at ho
  split at ho
  next hzero =>
    have he : x = 0 := le_antisymm (ha.2.trans (show (a.hi : ℝ) ≤ 0 by exact_mod_cast hzero)) hx
    simp [he,acceptance,not_lt_of_ge hr.1] at *
    exact ho
  next _ =>
    split at ho
    next hp =>
      have hp' : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < (a.lo : ℝ) by exact_mod_cast hp) ha.1
      have hm := rat_mul_sound u a r x hu ha
      have htest : (r < acceptance x y) ↔ r*x < y := by
        rw [acceptance,if_neg hp'.ne',lt_min_iff,lt_div_iff₀ hp']
        exact ⟨And.right,fun h => ⟨hr.2,h⟩⟩
      dsimp at ho
      split at ho
      next hlt =>
        have hl : r*x < y := hm.2.trans_lt ((show (↑(u.mul a).hi : ℝ) < ↑b.lo by exact_mod_cast hlt).trans_le hb.1)
        simp [htest.mpr hl] at *
        exact ho
      next _ =>
        split at ho
        next hle =>
          have hl : y ≤ r*x := hb.2.trans ((show (↑b.hi : ℝ) ≤ ↑(u.mul a).lo by exact_mod_cast hle).trans hm.1)
          simp [not_lt_of_ge hl,htest] at *
          exact ho
        next => contradiction
    next => contradiction

/-- Probability of the exact strict acceptance decision for a uniform
on [0,1). This includes zero and unit acceptance endpoints. -/
theorem real_acceptance_uniform_mass (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) {u | 0 ≤ u ∧ u < 1 ∧ u < acceptance x y} =
      ENNReal.ofReal (acceptance x y) := by
  have he : {u : ℝ | 0 ≤ u ∧ u < 1 ∧ u < acceptance x y} = Set.Ico 0 (acceptance x y) := by
    ext u
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,lt_of_lt_of_le h.2 (acceptance_le_one x y),h.2⟩
  rw [he,Real.volume_Ico,sub_zero]

/-- Finite-state MH with arbitrary nonnegative real weights and proposal
mass enclosures. Invalid/out-of-range candidate and unresolved acceptance
are not silently converted to holding. -/
def boxRealMH (p n x : Nat) (w : Nat → RatInterval) (Q : Nat → Nat → RatInterval)
    (u v : RatInterval) : Option Nat := do
  if x ≥ n then none else
    let y ← boxRealSelect p (Q x) n u
    let accept ← checkedFlux ((w x).mul (Q x y)) ((w y).mul (Q y x)) v
    return if accept then y else x

noncomputable def realMHReference (n x : Nat) (w : Nat → ℝ) (Q : Nat → Nat → ℝ) (u v : ℝ) : Option Nat := by
  classical
  exact if x ≥ n then none else do
    let y ← realSelect (Q x) n (u * realPrefix (Q x) n)
    return if v < acceptance (w x * Q x y) (w y * Q y x) then y else x

theorem box_real_mh_sound (p n x : Nat) (w : Nat → RatInterval) (Q : Nat → Nat → RatInterval)
    (wr : Nat → ℝ) (Qr : Nat → Nat → ℝ) (hw : ∀ i, Contains (w i).real (wr i))
    (hQ : ∀ i j, Contains (Q i j).real (Qr i j)) (hwr : ∀ i, 0 ≤ wr i) (hQr : ∀ i j, 0 ≤ Qr i j)
    (u v : RatInterval) (ur vr : ℝ) (hu : Contains u.real ur) (hv : Contains v.real vr) (hvr : 0 ≤ vr ∧ vr < 1)
    (out : Nat) (ho : boxRealMH p n x w Q u v = some out) : realMHReference n x wr Qr ur vr = some out := by
  unfold boxRealMH at ho
  split at ho
  next => contradiction
  next hx =>
    cases hy : boxRealSelect p (Q x) n u with
    | none => simp [hy] at ho
    | some y =>
      have hY := box_real_select_sound p (Q x) (Qr x) (hQ x) (hQr x) n u ur hu y hy
      cases ha : checkedFlux ((w x).mul (Q x y)) ((w y).mul (Q y x)) v with
      | none => simp [hy,ha] at ho
      | some b =>
        have hb := checked_flux_sound _ _ _ _ _ _ (rat_mul_sound _ _ _ _ (hw x) (hQ x y))
          (rat_mul_sound _ _ _ _ (hw y) (hQ y x)) hv (mul_nonneg (hwr x) (hQr x y))
          (mul_nonneg (hwr y) (hQr y x)) hvr b ha
        simp [hy,ha] at ho
        cases b <;> simp_all [realMHReference,hx,hY]

/-- Off-diagonal transition event of the actual real reference uses the
chosen candidate and the corresponding acceptance, not independent
acceptance of an unrelated proposal. -/
theorem real_mh_offdiag_iff (n x y : Nat) (w : Nat → ℝ) (Q : Nat → Nat → ℝ) (u v : ℝ)
    (hx : x < n) (hxy : x ≠ y) :
    realMHReference n x w Q u v = some y ↔
    realSelect (Q x) n (u*realPrefix (Q x) n) = some y ∧ v < acceptance (w x*Q x y) (w y*Q y x) := by
  unfold realMHReference
  simp only [not_le_of_gt hx,if_false]
  cases hs : realSelect (Q x) n (u*realPrefix (Q x) n) with
  | none => simp [hs]
  | some k =>
    by_cases h : v < acceptance (w x*Q x k) (w k*Q k x)
    · simp [hs,h]; aesop
    · by_cases hk : k = y
      · subst k; simp [hs,h,hxy]
      · simp [hs,h,hxy,hk]

/-- Independent continuous uniforms realize the actual off-diagonal
probability of finite MH. Normalized proposal rows are required. -/
theorem real_mh_offdiag_mass (n x y : Nat) (w : Nat → ℝ) (Q : Nat → Nat → ℝ)
    (hx : x < n) (hy : y < n) (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i)
    (hQ : ∀ i j, 0 ≤ Q i j) (hn : realPrefix (Q x) n = 1) :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume)
      {uv : ℝ × ℝ | (0 ≤ uv.1 ∧ uv.1 < 1) ∧ (0 ≤ uv.2 ∧ uv.2 < 1) ∧ realMHReference n x w Q uv.1 uv.2 = some y} =
      ENNReal.ofReal (Q x y * acceptance (w x*Q x y) (w y*Q y x)) := by
  have he : {uv : ℝ × ℝ | (0 ≤ uv.1 ∧ uv.1 < 1) ∧ (0 ≤ uv.2 ∧ uv.2 < 1) ∧ realMHReference n x w Q uv.1 uv.2 = some y} =
      ({u : ℝ | 0 ≤ u ∧ u < 1 ∧ realSelect (Q x) n (u*realPrefix (Q x) n) = some y} ×ˢ
        {v : ℝ | 0 ≤ v ∧ v < 1 ∧ v < acceptance (w x*Q x y) (w y*Q y x)}) := by
    ext uv
    simp only [Set.mem_setOf_eq,Set.mem_prod,real_mh_offdiag_iff n x y w Q uv.1 uv.2 hx hxy]
    tauto
  rw [he,MeasureTheory.Measure.prod_prod,real_select_uniform_mass _ (hQ x) _ _ (by rw [hn]; norm_num) hy,
    real_acceptance_uniform_mass _ _ (mul_nonneg (hw x) (hQ x y)) (mul_nonneg (hw y) (hQ y x)),hn,div_one]
  exact (ENNReal.ofReal_mul (hQ x y)).symm

end AxiomInfer.Finite

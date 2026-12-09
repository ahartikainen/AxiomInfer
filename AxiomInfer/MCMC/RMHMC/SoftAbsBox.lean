import AxiomInfer.MCMC.RMHMC.NumericalSoftAbs
import AxiomInfer.Numerics.ElementaryInterval
import AxiomInfer.Numerics.VectorInterval
import AxiomInfer.MCMC.RMHMC.DiagonalMetric
import AxiomInfer.MCMC.HMC.IntervalTrajectory

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.Numerics AxiomInfer.HMC

/-- Coarse globally valid SoftAbs bounds that do not divide by expm1 near
zero. They sharpen as the eigenvalue interval shrinks around zero. -/
theorem softAbs_positive_bounds (alpha x : ℝ) (ha : 0 < alpha) (hx : 0 < x) :
    x ≤ softAbs alpha x ∧ 1/alpha-x ≤ softAbs alpha x ∧ softAbs alpha x ≤ 1/alpha+x := by
  have ht : 0 < 2*alpha*x := by positivity
  have hE : 1 < Real.exp (2*alpha*x) := Real.one_lt_exp_iff.mpr ht
  have hneg : Real.exp (-(2*alpha*x)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have he := Real.add_one_le_exp (2*alpha*x)
  have hen := Real.add_one_le_exp (-(2*alpha*x))
  have hl : x ≤ softAbs alpha x := by
    rw [softAbs,if_neg hx.ne',le_div_iff₀ (sub_pos.mpr hE)]
    nlinarith
  have hu : softAbs alpha x ≤ 1/alpha+x := by
    rw [softAbs,if_neg hx.ne',div_le_iff₀ (sub_pos.mpr hE)]
    have he' : 2*alpha*x ≤ Real.exp (2*alpha*x)-1 := by linarith
    have hh := mul_le_mul_of_nonneg_left he' (show 0 ≤ 1/alpha by positivity)
    have heq : 1/alpha*(2*alpha*x)=2*x := by field_simp [ha.ne'] <;> ring
    rw [heq] at hh
    nlinarith
  have hd : 1/alpha-x ≤ softAbs alpha x := by
    rw [softAbs_stable_positive ha hx,le_div_iff₀ (sub_pos.mpr hneg)]
    have he' : 1-Real.exp (-(2*alpha*x)) ≤ 2*alpha*x := by linarith
    have hh := mul_le_mul_of_nonneg_left he' (show 0 ≤ 1/alpha by positivity)
    have heq : 1/alpha*(2*alpha*x)=2*x := by field_simp [ha.ne'] <;> ring
    rw [heq] at hh
    nlinarith
  exact ⟨hl,hd,hu⟩

theorem softAbs_global_bounds (alpha x : ℝ) (ha : 0 < alpha) :
    1/(2*alpha) ≤ softAbs alpha x ∧ 1/alpha-|x| ≤ softAbs alpha x ∧ softAbs alpha x ≤ 1/alpha+|x| := by
  by_cases hx : x = 0
  · subst x
    simp only [softAbs_zero,abs_zero,sub_zero,add_zero,le_refl,and_true]
    exact div_le_div_of_nonneg_left (by norm_num) ha (by linarith)
  · have hb := softAbs_positive_bounds alpha |x| ha (abs_pos.mpr hx)
    rw [softAbs_abs ha] at hb
    have he : 1/(2*alpha) = (1/alpha)/2 := by field_simp [ha.ne'] <;> ring
    rw [he]
    exact ⟨by linarith [hb.1,hb.2.1],hb.2⟩

def maxAbsBox (a : RatInterval) : ℚ := max |a.lo| |a.hi|

theorem max_abs_box_sound (a : RatInterval) (x : ℝ) (hx : Contains a.real x) : |x| ≤ (maxAbsBox a : ℝ) := by
  unfold maxAbsBox
  push_cast
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left |(a.lo : ℝ)| |(a.hi : ℝ)|)).trans ((neg_abs_le (a.lo : ℝ)).trans hx.1)
  · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

/-- Always valid positive enclosure on a rational interval of Hessian
eigenvalues, including intervals containing zero. It is conservative for
large eigenvalues and should be intersected with sharper spectral bounds. -/
def softAbsCoarseBox (alpha : ℚ) (a : RatInterval) : Option RatInterval :=
  if h : 0 < alpha then
    some ⟨max (1/(2*alpha)) (1/alpha-maxAbsBox a),1/alpha+maxAbsBox a,by
      have hp : 0 ≤ maxAbsBox a := (abs_nonneg _).trans (le_max_left _ _)
      apply max_le
      · have hh : 1/(2*alpha) ≤ 1/alpha := div_le_div_of_nonneg_left (by norm_num) h (by linarith)
        linarith
      · linarith⟩
  else none

theorem softAbs_coarse_box_sound (alpha : ℚ) (a out : RatInterval) (x : ℝ)
    (hx : Contains a.real x) (h : softAbsCoarseBox alpha a = some out) : Contains out.real (softAbs (alpha : ℝ) x) := by
  unfold softAbsCoarseBox at h
  split at h
  next ha =>
    rw [← Option.some.inj h]
    have hp : (0 : ℝ) < alpha := by exact_mod_cast ha
    have hb := softAbs_global_bounds (alpha : ℝ) x hp
    have hm := max_abs_box_sound a x hx
    change (↑(max (1/(2*alpha)) (1/alpha-maxAbsBox a)) : ℝ) ≤ softAbs (alpha : ℝ) x ∧
      softAbs (alpha : ℝ) x ≤ (↑(1/alpha+maxAbsBox a) : ℝ)
    push_cast
    exact ⟨max_le hb.1 (by linarith [hb.2.1]),by linarith [hb.2.2]⟩
  next => contradiction

theorem softAbs_coarse_box_positive (alpha : ℚ) (a out : RatInterval)
    (h : softAbsCoarseBox alpha a = some out) : 0 < out.lo := by
  unfold softAbsCoarseBox at h
  split at h
  next ha =>
    rw [← Option.some.inj h]
    exact lt_of_lt_of_le (by positivity : 0 < 1/(2*alpha)) (le_max_left _ _)
  next => contradiction

/-- Diagonal metric velocity and log determinant computed from the SAME
positive interval metric. The Hessian enclosure is supplied by AxiomAD's
future oracle. A coarse bound is safe but may require a tighter oracle. -/
def diagonalMetricBox {d : Nat} (p terms parts fuel : Nat) (alpha : ℚ) (lambda momentum : BoxVec d) :
    Option (BoxVec d × RatInterval) := do
  let masses := fun i => softAbsCoarseBox alpha (lambda i)
  if hm : ∀ i, (masses i).isSome then
    let m := fun i => (masses i).get (hm i)
    let vel := fun i => (momentum i).divPositive (m i)
    let logs := fun i => logInterval (m i) terms parts fuel
    if hv : ∀ i, (vel i).isSome then
      if hl : ∀ i, (logs i).isSome then
        some (fun i => (vel i).get (hv i),vectorSum p d (fun i => (logs i).get (hl i)))
      else none
    else none
  else none

theorem diagonal_metric_box_sound {d : Nat} (p terms parts fuel : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (lambda momentum : BoxVec d) (l r : Vec d) (hl : boxContains lambda l) (hr : boxContains momentum r)
    (out : BoxVec d × RatInterval) (ho : diagonalMetricBox p terms parts fuel alpha lambda momentum = some out) :
    boxContains out.1 (fun i => r i / softAbs (alpha : ℝ) (l i)) ∧
      Contains out.2.real (∑ i,Real.log (softAbs (alpha : ℝ) (l i))) := by
  unfold diagonalMetricBox at ho
  dsimp only at ho
  split at ho
  next hm =>
    split at ho
    next hv =>
      split at ho
      next hlogs =>
        rw [← Option.some.inj ho]
        have hM (i : Fin d) : Contains ((softAbsCoarseBox alpha (lambda i)).get (hm i)).real (softAbs (alpha : ℝ) (l i)) :=
          softAbs_coarse_box_sound _ _ _ _ (hl i) (Option.some_get (hm i)).symm
        constructor
        · intro i
          exact rat_div_positive_sound _ _ _ _ _ (hr i) (hM i) (Option.some_get (hv i)).symm
        · exact vector_sum_sound p d _ _ (fun i => log_interval_sound _ _ terms parts fuel _ (hM i) (Option.some_get (hlogs i)).symm)
      next => contradiction
    next => contradiction
  next => contradiction

end AxiomInfer.RMHMC

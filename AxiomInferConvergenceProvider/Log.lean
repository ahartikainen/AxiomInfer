import AxiomInfer.MCMC.RMHMC.AcceptanceResolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.Numerics AxiomInfer.RMHMC Filter
open scoped Topology BigOperators

/-- The Cayley variable maps positive rational arguments into (-1,1).
This direct series does not depend on resolving an exponential comparison
at a bisection midpoint. It uses exact rational arithmetic. -/
def logSeriesArgument (x : ℚ) : ℚ := (x-1)/(x+1)

def logSeriesCenter (x : ℚ) (n : Nat) : ℚ :=
  2 * ∑ i ∈ Finset.range n, logSeriesArgument x ^ (2*i+1) / (2*(i : ℚ)+1)

def logSeriesError (x : ℚ) (n : Nat) : ℚ :=
  2 * |logSeriesArgument x| ^ (2*n+1) / (1-logSeriesArgument x ^ 2)

theorem log_series_argument_lt_one (x : ℚ) (hx : 0 < x) : |logSeriesArgument x| < 1 := by
  have hp : 0 < x+1 := by linarith
  unfold logSeriesArgument
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith
  · apply (div_lt_iff₀ hp).mpr
    linarith

theorem log_series_error_nonneg (x : ℚ) (hx : 0 < x) (n : Nat) : 0 ≤ logSeriesError x n := by
  have ht := abs_lt.mp (log_series_argument_lt_one x hx)
  have hd : 0 < 1-logSeriesArgument x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (by linarith : 0 < 1+logSeriesArgument x)]
  unfold logSeriesError
  exact div_nonneg (by positivity) hd.le

/-- A total bracket on positive rationals, with an explicit tail bound. -/
def logSeriesPositive (x : ℚ) (hx : 0 < x) (n : Nat) : RatInterval :=
  ⟨logSeriesCenter x n - logSeriesError x n, logSeriesCenter x n + logSeriesError x n,
    by linarith [log_series_error_nonneg x hx n]⟩

theorem log_series_positive_sound (x : ℚ) (hx : 0 < x) (n : Nat) :
    Contains (logSeriesPositive x hx n).real (Real.log (x : ℝ)) := by
  let t : ℝ := (logSeriesArgument x : ℝ)
  have ht : |t| < 1 := by
    dsimp [t]
    exact_mod_cast log_series_argument_lt_one x hx
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have ht' : t = ((x : ℝ)-1)/((x : ℝ)+1) := by simp [t,logSeriesArgument]
  have he : (1+t)/(1-t) = (x : ℝ) := by
    rw [ht']
    have hp : (x : ℝ)+1 ≠ 0 := by positivity
    field_simp [hp]; ring
  have hbound := Real.sum_range_sub_log_div_le ht n
  rw [he] at hbound
  have hcenter : (logSeriesCenter x n : ℝ) = 2 * ∑ i ∈ Finset.range n, t ^ (2*i+1) / (2*(i : ℝ)+1) := by
    simp only [logSeriesCenter]
    push_cast
    rfl
  have herr : (logSeriesError x n : ℝ) = 2 * (|t| ^ (2*n+1) / (1-t^2)) := by
    simp only [logSeriesError]
    push_cast
    change 2 * |t| ^ (2*n+1) / (1-t^2) = _
    ring
  rcases abs_le.mp hbound with ⟨hl,hh⟩
  change (↑(logSeriesCenter x n-logSeriesError x n) : ℝ) ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) ≤ (↑(logSeriesCenter x n+logSeriesError x n) : ℝ)
  push_cast
  rw [hcenter,herr]
  constructor <;> linarith

theorem log_series_error_tendsto_zero (x : ℚ) (hx : 0 < x) :
    Tendsto (fun n => (logSeriesError x n : ℝ)) atTop (𝓝 0) := by
  let t : ℝ := (logSeriesArgument x : ℝ)
  have ht : |t| < 1 := by
    dsimp [t]
    exact_mod_cast log_series_argument_lt_one x hx
  have hsq : |t|^2 < 1 := by nlinarith [abs_nonneg t]
  have hp : Tendsto (fun n : Nat => (|t|^2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsq
  have hv : Tendsto (fun n : Nat => 2 * ((|t|^2)^n * |t|) / (1-t^2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hp.mul_const |t|)).div_const (1-t^2)
  convert hv using 1
  funext n
  simp only [logSeriesError]
  push_cast
  change 2 * |t|^(2*n+1) / (1-t^2) = _
  rw [pow_add,pow_mul,pow_one]

theorem log_series_positive_tightening (x : ℚ) (hx : 0 < x) :
    TighteningScalar (logSeriesPositive x hx) (Real.log (x : ℝ)) := by
  have hs := log_series_error_tendsto_zero x hx
  have hz : Tendsto (fun n => 2 * (logSeriesError x n : ℝ)) atTop (𝓝 0) := by
    simpa using hs.const_mul (2 : ℝ)
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hz
    have h := (log_series_positive_sound x hx n).1
    change (↑(logSeriesCenter x n-logSeriesError x n) : ℝ) ≤ Real.log (x : ℝ) at h
    have hh := (log_series_positive_sound x hx n).2
    change Real.log (x : ℝ) ≤ (↑(logSeriesCenter x n+logSeriesError x n) : ℝ) at hh
    change ‖(↑(logSeriesCenter x n-logSeriesError x n) : ℝ)-Real.log (x : ℝ)‖ ≤ _
    push_cast at h hh ⊢
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hz
    have h := (log_series_positive_sound x hx n).1
    have hh := (log_series_positive_sound x hx n).2
    change (↑(logSeriesCenter x n-logSeriesError x n) : ℝ) ≤ Real.log (x : ℝ) at h
    change Real.log (x : ℝ) ≤ (↑(logSeriesCenter x n+logSeriesError x n) : ℝ) at hh
    change ‖(↑(logSeriesCenter x n+logSeriesError x n) : ℝ)-Real.log (x : ℝ)‖ ≤ _
    push_cast at h hh ⊢
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith

/-- A direct logarithm oracle for positive intervals. The lower and upper
rational endpoints are evaluated independently; the hull is certified
without requiring a decision at a possibly exact comparison point. -/
def logSeriesInterval (a : RatInterval) (n : Nat) : Option RatInterval :=
  if h : 0 < a.lo then
    let l := logSeriesPositive a.lo h n
    let r := logSeriesPositive a.hi (h.trans_le a.ordered) n
    some ⟨min l.lo r.lo, max l.hi r.hi,
      (min_le_left _ _).trans (l.ordered.trans (le_max_left _ _))⟩
  else none

theorem log_series_interval_sound (a out : RatInterval) (n : Nat) (x : ℝ)
    (hx : Contains a.real x) (h : logSeriesInterval a n = some out) : Contains out.real (Real.log x) := by
  unfold logSeriesInterval at h
  split at h
  next hp =>
    rw [← Option.some.inj h]
    have hpR : (0 : ℝ) < a.lo := by exact_mod_cast hp
    have hl := (log_series_positive_sound a.lo hp n).1
    have hr := (log_series_positive_sound a.hi (hp.trans_le a.ordered) n).2
    change (↑(min (logSeriesPositive a.lo hp n).lo (logSeriesPositive a.hi (hp.trans_le a.ordered) n).lo) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ (↑(max (logSeriesPositive a.lo hp n).hi (logSeriesPositive a.hi (hp.trans_le a.ordered) n).hi) : ℝ)
    push_cast
    exact ⟨(min_le_left _ _).trans (hl.trans (Real.log_le_log hpR hx.1)),
      (Real.log_le_log (hpR.trans_le hx.1) hx.2).trans (hr.trans (le_max_right _ _))⟩
  next => contradiction

/-- For tightening inputs with a positive exact value, every sufficiently
precise input admits a finite logarithm evaluation. This does not yet
assert that using the same index as the series term count gives a
shrinking output for arbitrary varying endpoints. -/
theorem log_series_interval_eventually_available (a : Nat → RatInterval) (x : ℝ)
    (hx : 0 < x) (ha : TighteningScalar a x) :
    ∀ᶠ n in atTop, ∃ out, logSeriesInterval (a n) n = some out := by
  filter_upwards [tendsto_const_nhds.eventually_lt ha.1 hx] with n hn
  have hp : 0 < (a n).lo := by exact_mod_cast hn
  unfold logSeriesInterval
  rw [dite_eq_left hp]
  exact ⟨_,rfl⟩

/-- The direct series tail also shrinks when rational inputs vary and
converge to a strictly positive real. Eventually the transformed
arguments lie in one compact subinterval of (-1,1). -/
theorem log_series_error_sequence_tendsto_zero (a : Nat → ℚ) (x : ℝ)
    (hx : 0 < x) (ha : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (logSeriesError (a n) n : ℝ)) atTop (𝓝 0) := by
  let t : ℝ := (x-1)/(x+1)
  let ts : Nat → ℝ := fun n => (logSeriesArgument (a n) : ℝ)
  have hp : 0 < x+1 := by linarith
  have ht : |t| < 1 := by
    apply abs_lt.mpr
    dsimp [t]
    exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩
  have hts : Tendsto ts atTop (𝓝 t) := by
    have h := (ha.sub_const 1).div (ha.add_const 1) hp.ne'
    convert h using 1
    funext n
    simp [ts,logSeriesArgument]
  obtain ⟨r,hr,hr1⟩ := exists_between ht
  have hr0 : 0 < r := (abs_nonneg t).trans_lt hr
  have hden : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr1) (by linarith : 0 < 1+r)]
  have hpw : Tendsto (fun n : Nat => (r^2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith [hden])
  have hbound : Tendsto (fun n : Nat => 2 * r^(2*n+1)/(1-r^2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : Nat => 2 * ((r^2)^n*r)/(1-r^2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hpw.mul_const r)).div_const (1-r^2)
    convert h using 1
    funext n
    rw [pow_add,pow_mul,pow_one]
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [tendsto_const_nhds.eventually_lt ha hx] with n hn
    exact_mod_cast log_series_error_nonneg (a n) (by exact_mod_cast hn) n
  · filter_upwards [hts.abs.eventually_lt tendsto_const_nhds hr] with n hn
    have hsq : (ts n)^2 ≤ r^2 := by
      rw [← sq_abs (ts n)]
      exact pow_le_pow_left₀ (abs_nonneg _) hn.le 2
    have hd : 1-r^2 ≤ 1-(ts n)^2 := by linarith
    simp only [logSeriesError]
    push_cast
    change 2 * |ts n|^(2*n+1)/(1-(ts n)^2) ≤ 2*r^(2*n+1)/(1-r^2)
    calc
      _ ≤ 2 * |ts n|^(2*n+1)/(1-r^2) := div_le_div_of_nonneg_left (by positivity) hden hd
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hn.le _) (by norm_num)) hden.le

theorem log_series_endpoint_sequence_tendsto (a : Nat → ℚ) (x : ℝ)
    (hx : 0 < x) (ha : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((logSeriesCenter (a n) n-logSeriesError (a n) n : ℚ) : ℝ)) atTop (𝓝 (Real.log x)) ∧
    Tendsto (fun n => ((logSeriesCenter (a n) n+logSeriesError (a n) n : ℚ) : ℝ)) atTop (𝓝 (Real.log x)) := by
  have hl : Tendsto (fun n => Real.log (a n : ℝ)) atTop (𝓝 (Real.log x)) :=
    (Real.continuousAt_log hx.ne').tendsto.comp ha
  have he : Tendsto (fun n => 2 * (logSeriesError (a n) n : ℝ)) atTop (𝓝 0) := by
    simpa using (log_series_error_sequence_tendsto_zero a x hx ha).const_mul (2 : ℝ)
  have hp := tendsto_const_nhds.eventually_lt ha hx
  have hb : ∀ᶠ n in atTop,
      ((logSeriesCenter (a n) n-logSeriesError (a n) n : ℚ) : ℝ) ≤ Real.log (a n : ℝ) ∧
      Real.log (a n : ℝ) ≤ ((logSeriesCenter (a n) n+logSeriesError (a n) n : ℚ) : ℝ) := by
    filter_upwards [hp] with n hn
    exact log_series_positive_sound (a n) (by exact_mod_cast hn) n
  have hlow : Tendsto (fun n => Real.log (a n : ℝ) - 2 * (logSeriesError (a n) n : ℝ)) atTop (𝓝 (Real.log x)) := by
    simpa using hl.sub he
  have hhigh : Tendsto (fun n => Real.log (a n : ℝ) + 2 * (logSeriesError (a n) n : ℝ)) atTop (𝓝 (Real.log x)) := by
    simpa using hl.add he
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hl
    · filter_upwards [hb] with n hn
      push_cast at hn ⊢
      linarith [hn.2]
    · exact hb.mono fun _ hn => hn.1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hhigh
    · exact hb.mono fun _ hn => hn.2
    · filter_upwards [hb] with n hn
      push_cast at hn ⊢
      linarith [hn.1]

/-- Actual convergence of the direct series oracle on any tightening
positive input sequence, using the precision index as the term count.
The arbitrary placeholder below is only a witness for finitely many
unavailable evaluations, not a value returned by the oracle. -/
theorem log_series_interval_tightening (a : Nat → RatInterval) (x : ℝ)
    (hx : 0 < x) (ha : TighteningScalar a x) :
    ∃ out : Nat → RatInterval,
      (∀ᶠ n in atTop, logSeriesInterval (a n) n = some (out n)) ∧ TighteningScalar out (Real.log x) := by
  let out : Nat → RatInterval := fun n => (logSeriesInterval (a n) n).getD (RatInterval.point 0)
  have hp := tendsto_const_nhds.eventually_lt ha.1 hx
  have hlo := log_series_endpoint_sequence_tendsto (fun n => (a n).lo) x hx ha.1
  have hhi := log_series_endpoint_sequence_tendsto (fun n => (a n).hi) x hx ha.2
  refine ⟨out,?_,?_,?_⟩
  · filter_upwards [log_series_interval_eventually_available a x hx ha] with n hn
    obtain ⟨v,hv⟩ := hn
    simp [out,hv]
  · have hm := hlo.1.min hhi.1
    have hc : (fun n => min ((logSeriesCenter (a n).lo n-logSeriesError (a n).lo n : ℚ) : ℝ)
        ((logSeriesCenter (a n).hi n-logSeriesError (a n).hi n : ℚ) : ℝ)) =ᶠ[atTop]
        (fun n => ((out n).lo : ℝ)) := by
      filter_upwards [hp] with n hn
      have h : 0 < (a n).lo := by exact_mod_cast hn
      simp [out,logSeriesInterval,h,logSeriesPositive]
    exact Tendsto.congr' hc (by simpa using hm)
  · have hm := hlo.2.max hhi.2
    have hc : (fun n => max ((logSeriesCenter (a n).lo n+logSeriesError (a n).lo n : ℚ) : ℝ)
        ((logSeriesCenter (a n).hi n+logSeriesError (a n).hi n : ℚ) : ℝ)) =ᶠ[atTop]
        (fun n => ((out n).hi : ℝ)) := by
      filter_upwards [hp] with n hn
      have h : 0 < (a n).lo := by exact_mod_cast hn
      simp [out,logSeriesInterval,h,logSeriesPositive]
    exact Tendsto.congr' hc (by simpa using hm)

end AxiomInfer.Provider

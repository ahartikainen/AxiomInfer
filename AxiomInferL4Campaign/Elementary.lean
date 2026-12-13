import AxiomInferL4Campaign.Interval
import AxiomInfer.Numerics.ExpBox

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Provider Filter
open scoped Topology

/-- A convergent sequence of rational arguments, eventually within the
nonnegative domain, is enclosed by the existing exact bisection. -/
theorem sqrt_bracket_tightening (a : Nat → ℚ) (x : ℝ)
    (ha : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)) (hn : ∀ᶠ n in atTop, 0 ≤ a n) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, sqrtBracket (a n) n = some (b n)) ∧ TighteningScalar b (Real.sqrt x) := by
  let b : Nat → RatInterval := fun n => (sqrtBracket (a n) n).getD (RatInterval.point 0)
  have he : ∀ᶠ n in atTop, sqrtBracket (a n) n = some (b n) := by
    filter_upwards [hn] with n h
    simp [b,sqrtBracket,h]
  have hwidth : (fun n => ((b n).hi : ℝ) - (b n).lo) =ᶠ[atTop]
      (fun n => max 1 (a n : ℝ) * (1/(2:ℝ)^n)) := by
    filter_upwards [he] with n h
    have hw := sqrt_bracket_width (a n) n (b n) h
    have hw' : ((b n).width : ℝ) = ((max 1 (a n) / 2^n : ℚ) : ℝ) := congrArg (fun y : ℚ => (y : ℝ)) hw
    simpa [RatInterval.width,div_eq_mul_inv] using hw'
  have hw : Tendsto (fun n => ((b n).hi : ℝ) - (b n).lo) atTop (𝓝 0) := by
    apply Tendsto.congr' hwidth.symm
    simpa using (tendsto_const_nhds.max ha).mul grid_quantum_tends_zero
  have hs : ∀ᶠ n in atTop, Contains (b n).real (Real.sqrt (a n : ℝ)) :=
    he.mono (fun n h => sqrt_bracket_sound _ _ _ h)
  have hlim : Tendsto (fun n => Real.sqrt (a n : ℝ)) atTop (𝓝 (Real.sqrt x)) := Real.continuous_sqrt.continuousAt.tendsto.comp ha
  have hl : Tendsto (fun n => Real.sqrt (a n : ℝ) - (((b n).hi : ℝ)-(b n).lo)) atTop (𝓝 (Real.sqrt x)) := by
    simpa using hlim.sub hw
  have hh : Tendsto (fun n => Real.sqrt (a n : ℝ) + (((b n).hi : ℝ)-(b n).lo)) atTop (𝓝 (Real.sqrt x)) := by
    simpa using hlim.add hw
  refine ⟨b,he,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hlim
    · filter_upwards [hs] with n h
      have h2 := h.2
      change Real.sqrt (a n : ℝ) ≤ ((b n).hi : ℝ) at h2
      linarith
    · exact hs.mono (fun _ h => h.1)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hh
    · exact hs.mono (fun _ h => h.2)
    · filter_upwards [hs] with n h
      have h' := h.1
      change ((b n).lo : ℝ) ≤ Real.sqrt (a n : ℝ) at h'
      linarith

/-- Eventual nonnegative input bounds are needed at zero. Positive exact
inputs provide those bounds automatically at sufficiently high precision. -/
theorem sqrt_interval_tightening (a : Nat → RatInterval) (x : ℝ) (ha : TighteningScalar a x)
    (hn : ∀ᶠ n in atTop, 0 ≤ (a n).lo) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, sqrtInterval (a n) n = some (b n)) ∧ TighteningScalar b (Real.sqrt x) := by
  obtain ⟨l,hl,hlt⟩ := sqrt_bracket_tightening (fun n => (a n).lo) x ha.1 hn
  obtain ⟨r,hr,hrt⟩ := sqrt_bracket_tightening (fun n => (a n).hi) x ha.2 (hn.mono (fun n h => h.trans (a n).ordered))
  refine ⟨fun n => (l n).hull (r n),?_,?_,?_⟩
  · filter_upwards [hl,hr] with n h1 h2
    simp [sqrtInterval,h1,h2]
  · simpa [RatInterval.hull] using hlt.1.min hrt.1
  · simpa [RatInterval.hull] using hlt.2.max hrt.2

theorem sqrt_positive_interval_tightening (a : Nat → RatInterval) (x : ℝ)
    (hx : 0 < x) (ha : TighteningScalar a x) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, sqrtInterval (a n) n = some (b n)) ∧ TighteningScalar b (Real.sqrt x) := by
  apply sqrt_interval_tightening a x ha
  filter_upwards [tendsto_const_nhds.eventually_lt ha.1 hx] with n h
  exact_mod_cast h.le

/-- On the admissible reduced domain, the actual Taylor remainder
shrinks uniformly, including arguments which change with precision. -/
theorem exp_remainder_tends_zero (a : Nat → ℚ) (ha : ∀ᶠ n in atTop, |a n| ≤ 1) :
    Tendsto (fun n => (expRemainder (a n) n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : Nat => (2 : ℝ)/(n.factorial : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp factorial_tendsto_atTop
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun n => by unfold expRemainder; positivity)
  · filter_upwards [ha,eventually_gt_atTop (0 : Nat)] with n hn hp
    have hpow : |(a n : ℝ)|^n ≤ 1 := by
      have hh : |(a n : ℝ)| ≤ 1 := by exact_mod_cast hn
      simpa using pow_le_pow_left₀ (abs_nonneg _) hh n
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hsum : (n : ℝ)+1 ≤ 2*n := by
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
      linarith
    unfold expRemainder
    push_cast
    apply (div_le_div_iff₀ (mul_pos hf hn') hf).2
    have hm := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hm hf.le,mul_le_mul_of_nonneg_right hsum hf.le]

theorem exp_small_tightening (a : Nat → ℚ) (x : ℝ)
    (ha : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)) (h : ∀ᶠ n in atTop, |a n| ≤ 1) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, expSmall (a n) n = some (b n)) ∧ TighteningScalar b (Real.exp x) := by
  let b : Nat → RatInterval := fun n => (expSmall (a n) n).getD (RatInterval.point 0)
  have he : ∀ᶠ n in atTop, expSmall (a n) n = some (b n) := by
    filter_upwards [h,eventually_gt_atTop (0 : Nat)] with n h1 h2
    simp [b,expSmall,h1,h2]
  have hwidth : (fun n => ((b n).hi : ℝ) - (b n).lo) =ᶠ[atTop]
      (fun n => 2*(expRemainder (a n) n : ℝ)) := by
    filter_upwards [h,eventually_gt_atTop (0 : Nat)] with n h1 h2
    simp [b,expSmall,h1,h2]
    ring
  have hw : Tendsto (fun n => ((b n).hi : ℝ) - (b n).lo) atTop (𝓝 0) := by
    apply Tendsto.congr' hwidth.symm
    simpa using (exp_remainder_tends_zero a h).const_mul (2 : ℝ)
  have hs : ∀ᶠ n in atTop, Contains (b n).real (Real.exp (a n : ℝ)) :=
    he.mono (fun _ h' => exp_small_sound _ _ _ h')
  have hlim : Tendsto (fun n => Real.exp (a n : ℝ)) atTop (𝓝 (Real.exp x)) := Real.continuous_exp.continuousAt.tendsto.comp ha
  have hl : Tendsto (fun n => Real.exp (a n : ℝ) - (((b n).hi : ℝ)-(b n).lo)) atTop (𝓝 (Real.exp x)) := by
    simpa using hlim.sub hw
  have hh : Tendsto (fun n => Real.exp (a n : ℝ) + (((b n).hi : ℝ)-(b n).lo)) atTop (𝓝 (Real.exp x)) := by
    simpa using hlim.add hw
  refine ⟨b,he,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hlim
    · filter_upwards [hs] with n h'
      have h2 := h'.2
      change Real.exp (a n : ℝ) ≤ ((b n).hi : ℝ) at h2
      linarith
    · exact hs.mono (fun _ h' => h'.1)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hh
    · exact hs.mono (fun _ h' => h'.2)
    · filter_upwards [hs] with n h'
      have h1 := h'.1
      change ((b n).lo : ℝ) ≤ Real.exp (a n : ℝ) at h1
      linarith

theorem pow_nat_tightening (a : Nat → RatInterval) (x : ℝ) (ha : TighteningScalar a x) (k : Nat) :
    TighteningScalar (fun n => (a n).powNat k) (x^k) := by
  induction k with
  | zero => simpa [RatInterval.powNat] using gaussian_tightening_point 1
  | succ k ih => simpa [RatInterval.powNat,pow_succ] using gaussian_tightening_mul _ _ _ _ ih ha

/-- A fixed range-reduction budget suffices near any finite argument,
provided it strictly exceeds the magnitude of the exact argument. -/
theorem exp_enclose_tightening (a : Nat → ℚ) (x : ℝ) (parts : Nat)
    (hp : 0 < parts) (hx : |x| < (parts : ℝ)) (ha : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, expEnclose (a n) n parts = some (b n)) ∧ TighteningScalar b (Real.exp x) := by
  have hpR : 0 < (parts : ℝ) := by exact_mod_cast hp
  have hsmall : ∀ᶠ n in atTop, |a n / (parts : ℚ)| ≤ 1 := by
    filter_upwards [ha.abs.eventually_lt tendsto_const_nhds hx] with n hn
    have h : |(a n : ℝ) / (parts : ℝ)| ≤ 1 := by
      rw [abs_div,abs_of_pos hpR]
      exact (div_le_iff₀ hpR).mpr (by simpa using hn.le)
    exact_mod_cast h
  have hlim : Tendsto (fun n => ((a n / (parts : ℚ) : ℚ) : ℝ)) atTop (𝓝 (x/(parts : ℝ))) := by
    simpa using ha.div_const (parts : ℝ)
  obtain ⟨b,hb,ht⟩ := exp_small_tightening _ _ hlim hsmall
  refine ⟨fun n => (b n).powNat parts,?_,?_⟩
  · filter_upwards [hb] with n hn
    simp [expEnclose,hp.ne',hn]
  · have hh : (parts : ℝ) * (x/(parts : ℝ)) = x := by field_simp [hpR.ne']
    simpa only [← Real.exp_nat_mul,hh] using pow_nat_tightening b _ ht parts

theorem exp_box_tightening (a : Nat → RatInterval) (x : ℝ) (parts : Nat)
    (hp : 0 < parts) (hx : |x| < (parts : ℝ)) (ha : TighteningScalar a x) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, expBox (a n) n parts = some (b n)) ∧ TighteningScalar b (Real.exp x) := by
  obtain ⟨l,hl,hlt⟩ := exp_enclose_tightening _ _ parts hp hx ha.1
  obtain ⟨r,hr,hrt⟩ := exp_enclose_tightening _ _ parts hp hx ha.2
  refine ⟨fun n => (l n).hull (r n),?_,?_,?_⟩
  · filter_upwards [hl,hr] with n h1 h2
    simp [expBox,h1,h2]
  · simpa [RatInterval.hull] using hlt.1.min hrt.1
  · simpa [RatInterval.hull] using hlt.2.max hrt.2

end AxiomInfer.Campaign

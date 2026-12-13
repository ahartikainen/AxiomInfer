import AxiomInferGaussianProvider.Trial
import AxiomInfer.Numerics.VectorInterval

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Provider Filter
open scoped Topology

/-- The actual regrid operation adds at most one grid cell to each endpoint. -/
theorem regrid_endpoint_bounds (n : Nat) (a : RatInterval) :
    (a.lo : ℝ) - 1 / (2 : ℝ)^n ≤ ((a.regrid n).lo : ℝ) ∧
    ((a.regrid n).lo : ℝ) ≤ a.lo ∧
    (a.hi : ℝ) ≤ ((a.regrid n).hi : ℝ) ∧
    ((a.regrid n).hi : ℝ) ≤ (a.hi : ℝ) + 1 / (2 : ℝ)^n := by
  have h1 := round_down_le n a.lo
  have h2 := round_up_ge n a.hi
  have h3 := round_down_error n a.lo
  have h4 := round_up_error n a.hi
  simp only [RatInterval.regrid, RatInterval.toGrid, GridInterval.toRat, outward,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  simp only [gridValue,gridScale] at h1 h2 h3 h4
  exact ⟨by linarith, h1, h2, by linarith⟩

theorem grid_quantum_tends_zero : Tendsto (fun n : Nat => 1 / (2 : ℝ)^n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : Nat => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [div_pow,one_pow] using h

theorem regrid_tightening (a : Nat → RatInterval) (x : ℝ) (h : TighteningScalar a x) :
    TighteningScalar (fun n => (a n).regrid n) x := by
  have hlo : Tendsto (fun n => ((a n).lo : ℝ) - 1/(2:ℝ)^n) atTop (𝓝 x) := by
    simpa using h.1.sub grid_quantum_tends_zero
  have hhi : Tendsto (fun n => ((a n).hi : ℝ) + 1/(2:ℝ)^n) atTop (𝓝 x) := by
    simpa using h.2.add grid_quantum_tends_zero
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlo h.1
    (fun n => (regrid_endpoint_bounds n (a n)).1) (fun n => (regrid_endpoint_bounds n (a n)).2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le h.2 hhi
    (fun n => (regrid_endpoint_bounds n (a n)).2.2.1) (fun n => (regrid_endpoint_bounds n (a n)).2.2.2)⟩

theorem add_tightening (a b : Nat → RatInterval) (x y : ℝ)
    (ha : TighteningScalar a x) (hb : TighteningScalar b y) :
    TighteningScalar (fun n => (a n).add (b n)) (x+y) := by
  exact ⟨by simpa [RatInterval.add] using ha.1.add hb.1,by simpa [RatInterval.add] using ha.2.add hb.2⟩

/-- Actual recursive outward-rounded vectorSum, including zero dimension. -/
theorem vector_sum_tightening (d : Nat) (a : Nat → Fin d → RatInterval) (x : Fin d → ℝ)
    (h : ∀ i, TighteningScalar (fun n => a n i) (x i)) :
    TighteningScalar (fun n => vectorSum n d (a n)) (∑ i, x i) := by
  induction d with
  | zero => simpa [vectorSum] using gaussian_tightening_point 0
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    exact regrid_tightening _ _ (add_tightening _ _ _ _ (h 0)
      (ih (fun n i => a n i.succ) (fun i => x i.succ) (fun i => h i.succ)))

theorem vector_dot_tightening {d : Nat} (a b : Nat → Fin d → RatInterval) (x y : Fin d → ℝ)
    (ha : ∀ i, TighteningScalar (fun n => a n i) (x i)) (hb : ∀ i, TighteningScalar (fun n => b n i) (y i)) :
    TighteningScalar (fun n => vectorDot n (a n) (b n)) (∑ i, x i * y i) :=
  vector_sum_tightening d _ _ (fun i => gaussian_tightening_mul _ _ _ _ (ha i) (hb i))

theorem matrix_vector_tightening {m d : Nat} (a : Nat → Fin m → Fin d → RatInterval)
    (b : Nat → Fin d → RatInterval) (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ)
    (ha : ∀ i j, TighteningScalar (fun n => a n i j) (A i j)) (hb : ∀ j, TighteningScalar (fun n => b n j) (x j)) :
    ∀ i, TighteningScalar (fun n => matrixVector n (a n) (b n) i) (∑ j, A i j * x j) :=
  fun i => vector_dot_tightening _ _ _ _ (ha i) hb

/-- Eventual availability and endpoint convergence for actual positive division,
not merely for a mathematical reciprocal. -/
theorem positive_recip_tightening (a : Nat → RatInterval) (x : ℝ) (hx : 0 < x)
    (ha : TighteningScalar a x) :
    ∃ b : Nat → RatInterval, (∀ᶠ n in atTop, (a n).recipPositive = some (b n)) ∧ TighteningScalar b x⁻¹ := by
  let b : Nat → RatInterval := fun n => ((a n).recipPositive).getD (RatInterval.point 0)
  have hp := tendsto_const_nhds.eventually_lt ha.1 hx
  refine ⟨b,?_,?_,?_⟩
  · filter_upwards [hp] with n hn
    have h : 0 < (a n).lo := by exact_mod_cast hn
    simp [b,RatInterval.recipPositive,h]
  · apply Tendsto.congr' _ (ha.2.inv₀ hx.ne')
    filter_upwards [hp] with n hn
    have h : 0 < (a n).lo := by exact_mod_cast hn
    simp [b,RatInterval.recipPositive,h]
  · apply Tendsto.congr' _ (ha.1.inv₀ hx.ne')
    filter_upwards [hp] with n hn
    have h : 0 < (a n).lo := by exact_mod_cast hn
    simp [b,RatInterval.recipPositive,h]

theorem positive_div_tightening (a b : Nat → RatInterval) (x y : ℝ) (hy : 0 < y)
    (ha : TighteningScalar a x) (hb : TighteningScalar b y) :
    ∃ c : Nat → RatInterval, (∀ᶠ n in atTop, (a n).divPositive (b n) = some (c n)) ∧ TighteningScalar c (x/y) := by
  obtain ⟨r,hr,ht⟩ := positive_recip_tightening b y hy hb
  refine ⟨fun n => (a n).mul (r n),?_,?_⟩
  · filter_upwards [hr] with n hn
    simp [RatInterval.divPositive,hn]
  · rw [div_eq_mul_inv]
    exact gaussian_tightening_mul _ _ _ _ ha ht

end AxiomInfer.Campaign

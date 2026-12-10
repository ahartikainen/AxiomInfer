import AxiomInfer.MCMC.RMHMC.MatrixCertificate
import AxiomInfer.MCMC.RMHMC.DividedDifferenceBox

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC
open scoped BigOperators Matrix.Norms.Elementwise

/-- The basis search uses rational midpoints, but all subsequent
certification is over the entire input box. -/
def spectralMidpoint {d : Nat} (a : BoxMat d) : RatMat d :=
  Matrix.of fun i j => ((a i j).lo+(a i j).hi)/2

def spectralEntryBudget (a : RatInterval) (x : ℚ) : ℚ :=
  max 0 (max (x-a.lo) (a.hi-x))

theorem spectral_entry_budget_nonneg (a : RatInterval) (x : ℚ) :
    0 ≤ spectralEntryBudget a x := le_max_left _ _

/-- Entrywise residual radius, with the empty matrix handled by the
empty sum. Conservative sum rather than an uncertified eigensolver norm. -/
def spectralResidualBudget {d : Nat} (a : BoxMat d) (U : RatMat d) (s : Fin d → ℚ) : ℚ :=
  ∑ i, ∑ j, spectralEntryBudget (a i j) (rationalSpectralMatrix U s i j)

theorem spectral_residual_budget_nonneg {d : Nat} (a : BoxMat d) (U : RatMat d) (s : Fin d → ℚ) :
    0 ≤ spectralResidualBudget a U s :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => spectral_entry_budget_nonneg _ _

theorem spectral_entry_budget_le {d : Nat} (a : BoxMat d) (U : RatMat d) (s : Fin d → ℚ) (i j : Fin d) :
    spectralEntryBudget (a i j) (rationalSpectralMatrix U s i j) ≤ spectralResidualBudget a U s := by
  apply le_trans (Finset.single_le_sum (f := fun k => spectralEntryBudget (a i k) (rationalSpectralMatrix U s i k))
    (fun k _ => spectral_entry_budget_nonneg _ _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun k : Fin d => ∑ l : Fin d, spectralEntryBudget (a k l) (rationalSpectralMatrix U s k l))
    (fun k _ => Finset.sum_nonneg fun l _ => spectral_entry_budget_nonneg _ _) (Finset.mem_univ i)

theorem spectral_residual_budget_check {d : Nat} (a : BoxMat d) (U : RatMat d) (s : Fin d → ℚ)
    (hU : orthogonalCheck U = true) : spectralResidualCheck a U s (spectralResidualBudget a U s) = true := by
  unfold spectralResidualCheck
  rw [hU, Bool.true_and]
  apply decide_eq_true
  refine ⟨spectral_residual_budget_nonneg _ _ _,fun i j => ?_⟩
  have h := spectral_entry_budget_le a U s i j
  have hl : rationalSpectralMatrix U s i j-(a i j).lo ≤ spectralEntryBudget (a i j) (rationalSpectralMatrix U s i j) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hu : (a i j).hi-rationalSpectralMatrix U s i j ≤ spectralEntryBudget (a i j) (rationalSpectralMatrix U s i j) :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨by linarith only [hl,h],by linarith only [hu,h]⟩

structure DenseSpectralCandidate (d : Nat) where
  basis : RatMat d
  values : Fin d → ℚ
  radius : ℚ

/-- A deterministic bounded rational sweep plus a checked residual
radius. Neither eigenvalue separation nor successful diagonalization
of an arbitrary finite angle grid is assumed. -/
def wholeBoxSpectralCandidate {d : Nat} (a : BoxMat d) (rs : List (Rotation d)) : DenseSpectralCandidate d :=
  let c := spectralCandidate (spectralMidpoint a) rs
  ⟨c.1,c.2,spectralResidualBudget a c.1 c.2⟩

theorem whole_box_spectral_candidate_checked {d : Nat} (a : BoxMat d) (rs : List (Rotation d)) :
    let c := wholeBoxSpectralCandidate a rs
    spectralResidualCheck a c.basis c.values c.radius = true := by
  dsimp [wholeBoxSpectralCandidate]
  exact spectral_residual_budget_check _ _ _ (spectral_candidate_orthogonal _ _)

/-- A zero whole-box residual really implies an exact spectral witness,
not merely approximate agreement at the midpoint. -/
theorem zero_spectral_residual_exact {d : Nat} (a : BoxMat d) (X : DenseMat d) (hx : matContains a X)
    (U : RatMat d) (s : Fin d → ℚ) (h : spectralResidualCheck a U s 0 = true) :
    ∃ B : OrthogonalBasis d, B.U = castMat U ∧ X = spectralCompose B.U (fun i => (s i : ℝ)) := by
  obtain ⟨B,hB,_,he⟩ := spectral_residual_sound a X hx U s 0 h
  refine ⟨B,hB,?_⟩
  ext i j
  have hh := he i j
  norm_num at hh
  exact sub_eq_zero.mp hh

/-- A tighter point-mass enclosure, using Round 44's cancellation-free
scalar evaluator, with the older global bounds as a safe fallback. -/
def refinedPointMass (alpha : ℚ) (terms parts : Nat) (x : ℚ) : Option RatInterval :=
  match robustScalarMetricBox alpha terms parts (RatInterval.point x) with
  | some m => some m.mass
  | none => softAbsCoarseBox alpha (RatInterval.point x)

theorem refined_point_mass_sound (alpha : ℚ) (terms parts : Nat) (x : ℚ) (o : RatInterval)
    (h : refinedPointMass alpha terms parts x = some o) : Contains o.real (softAbs (alpha : ℝ) (x : ℝ)) := by
  unfold refinedPointMass at h
  cases hm : robustScalarMetricBox alpha terms parts (RatInterval.point x) with
  | none => exact softAbs_coarse_box_sound alpha _ _ _ (rat_point_sound x) (by simpa [hm] using h)
  | some m =>
    simp [hm] at h
    rw [← h]
    exact (robust_scalar_metric_box_sound _ _ _ _ _ (rat_point_sound x) _ hm).1

/-- The candidate basis is an exact rational orthogonal basis of its
OWN reconstructed matrix, not of the unknown true Hessian. Inflate the
refined metric via the proved backward-error bound. -/
def refinedDenseMetricBox {d : Nat} (bits terms parts : Nat) (alpha : ℚ) (a : BoxMat d)
    (c : DenseSpectralCandidate d) : Option (BoxMat d) := do
  if spectralResidualCheck a c.basis c.values c.radius then
    let masses ← gatherOptions (fun i => refinedPointMass alpha terms parts (c.values i))
    let m := boxMatMul bits (boxMatMul bits (pointMatrix c.basis) (diagonalBoxes masses)) (pointMatrix c.basis.transpose)
    return fun i j => inflate (m i j) ((d : ℚ)^4*c.radius)
  else none

theorem refined_dense_metric_box_sound {d : Nat} (bits terms parts : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (a : BoxMat d) (X : DenseMat d) (hx : matContains a X) (hH : X.IsHermitian)
    (c : DenseSpectralCandidate d) (o : BoxMat d) (ho : refinedDenseMetricBox bits terms parts alpha a c = some o) :
    matContains o (spectralFunction (softAbs (alpha : ℝ)) X) := by
  unfold refinedDenseMetricBox at ho
  split at ho
  next hc =>
    obtain ⟨B,hB,hd,hr⟩ := spectral_residual_sound a X hx c.basis c.values c.radius hc
    let s : Vec d := fun i => c.values i
    let X0 := spectralCompose B.U s
    have hH0 := spectral_compose_hermitian B.U s
    have hback := softabs_backward_error (alpha : ℝ) (by exact_mod_cast ha) X X0 hH hH0 (c.radius : ℝ) hd hr
    cases hm : gatherOptions (fun i => refinedPointMass alpha terms parts (c.values i)) with
    | none => simp [hm] at ho
    | some masses =>
      simp [hm] at ho
      rw [← ho]
      have hmass (i : Fin d) : Contains (masses i).real (softAbs (alpha : ℝ) (s i)) :=
        refined_point_mass_sound _ _ _ _ _ ((gather_options_some _ masses).mp hm i)
      have hU : matContains (pointMatrix c.basis) B.U := by rw [hB]; exact fun i j => rat_point_sound (c.basis i j)
      have hUT : matContains (pointMatrix c.basis.transpose) B.U.transpose := fun i j => hU j i
      have hm0 := box_mat_mul_sound bits _ _ _ _ (box_mat_mul_sound bits _ _ _ _ hU (diagonal_boxes_sound masses _ hmass)) hUT
      intro i j
      apply inflate_sound _ _ _ _ (hm0 i j)
      have he := spectral_function_witness (softAbs (alpha : ℝ)) hH0 B s rfl
      change |spectralFunction (softAbs (alpha : ℝ)) X i j-spectralCompose B.U (softAbs (alpha : ℝ) ∘ s) i j| ≤ (((d : ℚ)^4*c.radius : ℚ) : ℝ)
      rw [← he]
      push_cast
      exact hback i j
  next => simp at ho

/-- Every orthogonal column has an entry of magnitude at least 1/d.
The weaker 1/d bound suffices and avoids rational square roots. -/
theorem orthogonal_column_large {d : Nat} (B : OrthogonalBasis d) (j : Fin d) :
    ∃ i, 1 ≤ (d : ℝ) * |B.U i j| := by
  by_contra! h
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hs := congrArg (fun A : DenseMat d => A j j) B.left
  change (B.U.transpose * B.U) j j = (1 : DenseMat d) j j at hs
  simp [Matrix.mul_apply,Matrix.one_apply] at hs
  have ht (i : Fin d) : B.U i j * B.U i j < 1/(d:ℝ) := by
    have hb := orthogonal_entry_abs B i j
    have hh : |B.U i j| < 1 / (d : ℝ) := (lt_div_iff₀ hd).2 (by simpa [mul_comm] using h i)
    have he : |B.U i j| * |B.U i j| ≤ |B.U i j| := by
      simpa using mul_le_mul_of_nonneg_left hb (abs_nonneg (B.U i j))
    rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)] at he
    exact he.trans_lt hh
  have hsum : (∑ i, B.U i j * B.U i j) < ∑ _i : Fin d, (1/(d:ℝ)) :=
    Finset.sum_lt_sum (fun i _ => (ht i).le) ⟨j,Finset.mem_univ _,ht j⟩
  rw [hs] at hsum
  simpa [hd.ne'] using hsum

/-- Backward residual also localizes each true eigenvalue to a candidate
value, without ordering or one-to-one matching of eigenvectors. -/
theorem spectral_residual_value_coverage {d : Nat} (B C : OrthogonalBasis d) (s t : Vec d)
    (delta : ℝ) (hd : 0 ≤ delta)
    (he : ∀ i j, |spectralCompose C.U t i j - spectralCompose B.U s i j| ≤ delta)
    (j : Fin d) : ∃ i, |t j - s i| ≤ (d : ℝ)^3 * delta := by
  let E := spectralCompose C.U t - spectralCompose B.U s
  have hE : ‖E‖ ≤ delta := (Matrix.norm_le_iff hd).2 (fun i j => by simpa [E,Real.norm_eq_abs] using he i j)
  obtain ⟨i,hi⟩ := orthogonal_column_large (changeBasis B C) j
  change 1 ≤ (d : ℝ) * |(B.U.transpose*C.U) i j| at hi
  have hM := (Matrix.norm_apply_le_norm (B.U.transpose*E*C.U) (i := i) (j := j)).trans (mixed_norm_bound B C E)
  have hm : |(t j-s i)*(B.U.transpose*C.U) i j| ≤ (d : ℝ)^2*delta := by
    rw [Real.norm_eq_abs] at hM
    change |(B.U.transpose*(spectralCompose C.U t-spectralCompose B.U s)*C.U) i j| ≤ _ at hM
    rw [spectral_mixed_difference] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  refine ⟨i,?_⟩
  calc
    |t j-s i| = |t j-s i| * 1 := by ring
    _ ≤ |t j-s i| * ((d : ℝ)*|(B.U.transpose*C.U) i j|) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    _ = (d : ℝ)*|(t j-s i)*(B.U.transpose*C.U) i j| := by rw [abs_mul]; ring
    _ ≤ (d : ℝ)*((d : ℝ)^2*delta) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

theorem checked_candidate_value_coverage {d : Nat} (a : BoxMat d) (X : DenseMat d) (hx : matContains a X)
    (hH : X.IsHermitian) (c : DenseSpectralCandidate d)
    (hc : spectralResidualCheck a c.basis c.values c.radius = true) (j : Fin d) :
    ∃ i, |hH.eigenvalues j - (c.values i : ℝ)| ≤ (d : ℝ)^3*(c.radius : ℝ) := by
  obtain ⟨B,hB,hd,he⟩ := spectral_residual_sound a X hx c.basis c.values c.radius hc
  apply spectral_residual_value_coverage B (hermitianBasis hH) _ _ _ hd _ j
  rw [← hermitian_spectral_witness hH]
  exact he

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.ApproximateSpectral
import AxiomInfer.MCMC.RMHMC.DenseForce

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC
open scoped BigOperators Matrix.Norms.Elementwise

/-- Deliberately slow executable Laplace expansion over the whole matrix
box. This is a reference for small matrices, not a production solver. -/
def determinantBox (p : Nat) : (d : Nat) → BoxMat d → RatInterval
  | 0, _ => RatInterval.point 1
  | d+1, A => vectorSum p (d+1) (fun j =>
      ((RatInterval.point ((-1 : ℚ)^j.val)).mul (A 0 j)).mul
        (determinantBox p d (fun i k => A i.succ (j.succAbove k))))

theorem determinant_box_sound (p d : Nat) (a : BoxMat d) (A : DenseMat d)
    (ha : matContains a A) : Contains (determinantBox p d a).real A.det := by
  induction d with
  | zero => simpa [determinantBox,Matrix.det_fin_zero] using rat_point_sound 1
  | succ d ih =>
    rw [determinantBox,Matrix.det_succ_row_zero]
    apply vector_sum_sound
    intro j
    have hs : Contains (RatInterval.point ((-1 : ℚ)^j.val)).real ((-1 : ℝ)^j.val) := by
      simpa only [Rat.cast_pow,Rat.cast_neg,Rat.cast_one] using rat_point_sound ((-1 : ℚ)^j.val)
    exact rat_mul_sound _ _ _ _ (rat_mul_sound _ _ _ _ hs (ha 0 j))
      (ih _ (A.submatrix Fin.succ j.succAbove) (fun i k => ha i.succ (j.succAbove k)))

def adjugateBox {d : Nat} (p : Nat) (a : BoxMat d) : BoxMat d := fun i j =>
  determinantBox p d (fun k l => if k = j then RatInterval.point (if l = i then 1 else 0) else a k l)

theorem adjugate_box_sound {d : Nat} (p : Nat) (a : BoxMat d) (A : DenseMat d)
    (ha : matContains a A) : matContains (adjugateBox p a) A.adjugate := by
  intro i j
  change Contains (adjugateBox p a i j).real (A.adjugate i j)
  rw [Matrix.adjugate_apply]
  apply determinant_box_sound
  intro k l
  by_cases hk : k = j
  · subst k
    by_cases hl : l = i
    · subst l; simpa [Matrix.updateRow_apply,Pi.single_apply,adjugateBox] using rat_point_sound 1
    · simpa [Matrix.updateRow_apply,Pi.single_apply,hl,adjugateBox] using rat_point_sound 0
  · simpa [Matrix.updateRow_apply,hk,adjugateBox] using ha k l

/-- A positive determinant must be certified; otherwise return unresolved.
Never infer singularity from a failed certificate. -/
def inverseLogdetBox {d : Nat} (p terms parts fuel : Nat) (a : BoxMat d) : Option (BoxMat d × RatInterval) := do
  let det := determinantBox p d a
  let recip ← det.recipPositive
  let ld ← logInterval det terms parts fuel
  return (fun i j => ((adjugateBox p a i j).mul recip).regrid p,ld)

theorem positive_recip_domain (a r : RatInterval) (h : a.recipPositive = some r) : 0 < a.lo := by
  unfold RatInterval.recipPositive at h
  split at h
  · assumption
  · contradiction

theorem inverse_logdet_box_sound {d : Nat} (p terms parts fuel : Nat) (a : BoxMat d) (A : DenseMat d)
    (ha : matContains a A) (out : BoxMat d × RatInterval)
    (ho : inverseLogdetBox p terms parts fuel a = some out) :
    0 < A.det ∧ matContains out.1 A⁻¹ ∧ Contains out.2.real (Real.log A.det) := by
  unfold inverseLogdetBox at ho
  let det := determinantBox p d a
  have hd : Contains det.real A.det := determinant_box_sound p d a A ha
  change ((det.recipPositive).bind fun recip => (logInterval det terms parts fuel).bind fun ld =>
      some (fun i j => ((adjugateBox p a i j).mul recip).regrid p,ld)) = some out at ho
  cases hr : det.recipPositive with
  | none => simp [hr] at ho
  | some r =>
    simp only [hr,Option.bind_some] at ho
    cases hl : logInterval det terms parts fuel with
    | none => simp [hl] at ho
    | some ld =>
      simp [hl] at ho
      rw [← ho]
      have hp : 0 < A.det := (show (0:ℝ) < det.lo by exact_mod_cast positive_recip_domain det r hr).trans_le hd.1
      refine ⟨hp,?_,log_interval_sound det ld terms parts fuel A.det hd hl⟩
      intro i j
      have hinv := rat_recip_positive_sound det r A.det hd hr
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      change Contains (((adjugateBox p a i j).mul r).regrid p).real (A.det⁻¹ * A.adjugate i j)
      rw [mul_comm]
      exact rat_regrid_sound p _ _ (rat_mul_sound _ _ _ _ (adjugate_box_sound p a A ha i j) hinv)

/-- Basis-independent, coarse derivative bound. It can be too wide for
an implicit solver; refinement must not claim success simply because a
finite enclosure exists. -/
def matrixAbsBudget {d : Nat} (a : BoxMat d) : ℚ := ∑ i, ∑ j, maxAbsBox (a i j)

theorem matrix_abs_budget_nonneg {d : Nat} (a : BoxMat d) : 0 ≤ matrixAbsBudget a := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (abs_nonneg _).trans (le_max_left _ _)

theorem matrix_abs_budget_sound {d : Nat} (a : BoxMat d) (A : DenseMat d) (ha : matContains a A) :
    ‖A‖ ≤ (matrixAbsBudget a : ℝ) := by
  apply (Matrix.norm_le_iff (by exact_mod_cast matrix_abs_budget_nonneg a)).2
  intro i j
  rw [Real.norm_eq_abs]
  apply (max_abs_box_sound _ _ (ha i j)).trans
  have h : maxAbsBox (a i j) ≤ matrixAbsBudget a := by
    apply le_trans (Finset.single_le_sum (f := fun k => maxAbsBox (a i k)) (fun k _ => (abs_nonneg _).trans (le_max_left _ _)) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k : Fin d => ∑ l : Fin d, maxAbsBox (a k l)) (fun k _ => Finset.sum_nonneg fun l _ => (abs_nonneg _).trans (le_max_left _ _)) (Finset.mem_univ i)
  exact_mod_cast h

theorem softabs_differential_norm {d : Nat} (B : OrthogonalBasis d) (s : Vec d) (alpha : ℝ) (ha : 0 < alpha) (E : DenseMat d) :
    ‖spectralDifferential B s (softAbs alpha) E‖ ≤ (d : ℝ)^4*‖E‖ := by
  let W : DenseMat d := Matrix.of fun i j => scalarDivDiff (softAbs alpha) (s i) (s j) * (B.U.transpose*E*B.U) i j
  have hW : ‖W‖ ≤ ‖B.U.transpose*E*B.U‖ := by
    apply (Matrix.norm_le_iff (norm_nonneg _)).2
    intro i j
    change ‖scalarDivDiff (softAbs alpha) (s i) (s j) * (B.U.transpose*E*B.U) i j‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (softabs_dd_abs_le_one alpha _ _ ha)
      (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (B.U.transpose*E*B.U) (i := i) (j := j)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [spectral_diff_apply]
  change ‖B.U * W * B.U.transpose‖ ≤ _
  have hrec := mixed_norm_bound (transposeBasis B) (transposeBasis B) W
  have hrec' : ‖B.U * W * B.U.transpose‖ ≤ (d : ℝ)^2*‖W‖ := by simpa [transposeBasis] using hrec
  calc
    _ ≤ (d : ℝ)^2*‖W‖ := hrec'
    _ ≤ (d : ℝ)^2*‖B.U.transpose*E*B.U‖ := mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ (d : ℝ)^2*((d : ℝ)^2*‖E‖) := mul_le_mul_of_nonneg_left (mixed_norm_bound B B E) (by positivity)
    _ = _ := by ring

def coarseMetricDerivativeBox {d : Nat} (e : BoxMat d) : BoxMat d := fun _ _ =>
  inflate (RatInterval.point 0) ((d : ℚ)^4*matrixAbsBudget e)

theorem coarse_metric_derivative_box_sound {d : Nat} (e : BoxMat d) (E : DenseMat d) (he : matContains e E)
    (B : OrthogonalBasis d) (s : Vec d) (alpha : ℝ) (ha : 0 < alpha) :
    matContains (coarseMetricDerivativeBox e) (spectralDifferential B s (softAbs alpha) E) := by
  intro i j
  apply inflate_sound _ _ _ _ (rat_point_sound 0)
  push_cast
  rw [sub_zero]
  have h := (Matrix.norm_apply_le_norm (spectralDifferential B s (softAbs alpha) E) (i := i) (j := j)).trans
    (softabs_differential_norm B s alpha ha E)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (matrix_abs_budget_sound e E he) (by positivity))

def approximateForceBox {d : Nat} (p terms parts fuel : Nat) (alpha delta : ℚ)
    (hess : BoxMat d) (U : RatMat d) (s : Fin d → ℚ) (g momentum : BoxVec d) (D : Fin d → BoxMat d) :
    Option ((BoxVec d × BoxVec d) × RatInterval) := do
  let metric ← approximateMetricBox p alpha delta hess U s
  let (inv,ld) ← inverseLogdetBox p terms parts fuel metric
  return (boxDenseForce p g inv (fun i => coarseMetricDerivativeBox (D i)) momentum,ld)

theorem approximate_force_box_sound {d : Nat} (p terms parts fuel : Nat) (alpha delta : ℚ) (ha : 0 < alpha)
    (hess : BoxMat d) (A : DenseMat d) (hA : matContains hess A) (hH : A.IsHermitian)
    (U : RatMat d) (s : Fin d → ℚ) (gb pb : BoxVec d) (g r : Vec d) (hg : boxContains gb g) (hp : boxContains pb r)
    (D : Fin d → BoxMat d) (E : Fin d → DenseMat d) (hE : ∀ i, matContains (D i) (E i))
    (out : (BoxVec d × BoxVec d) × RatInterval)
    (ho : approximateForceBox p terms parts fuel alpha delta hess U s gb pb D = some out) :
    let G := spectralFunction (softAbs (alpha : ℝ)) A
    let DG := fun i => spectralDifferential (hermitianBasis hH) hH.eigenvalues (softAbs (alpha : ℝ)) (E i)
    boxContains out.1.1 (denseForceFormula g G⁻¹ DG r) ∧
      boxContains out.1.2 (G⁻¹.mulVec r) ∧ Contains out.2.real (Real.log G.det) := by
  unfold approximateForceBox at ho
  cases hm : approximateMetricBox p alpha delta hess U s with
  | none => simp [hm] at ho
  | some metric =>
    simp only [hm,Option.bind_some] at ho
    cases hi : inverseLogdetBox p terms parts fuel metric with
    | none => simp [hi] at ho
    | some pair =>
      simp [hi] at ho
      rw [← ho]
      have hG := approximate_metric_box_sound p alpha delta ha hess A hA hH U s metric hm
      have hI := inverse_logdet_box_sound p terms parts fuel metric _ hG pair hi
      have hD := fun i => coarse_metric_derivative_box_sound (D i) (E i) (hE i) (hermitianBasis hH) hH.eigenvalues (alpha : ℝ) (by exact_mod_cast ha)
      exact ⟨(box_dense_force_sound p gb pb pair.1 _ g r _ _ hg hp hI.2.1 hD).1,
        (box_dense_force_sound p gb pb pair.1 _ g r _ _ hg hp hI.2.1 hD).2,hI.2.2⟩

end AxiomInfer.RMHMC

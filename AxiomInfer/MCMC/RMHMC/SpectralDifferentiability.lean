import AxiomInfer.MCMC.RMHMC.SpectralFrechet

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open scoped BigOperators Matrix.Norms.Elementwise Topology
open Filter Asymptotics
open Classical

/-- The spectral theorem supplies an exact orthogonal witness for every
real symmetric matrix. No smooth eigenvector selection is assumed. -/
noncomputable def hermitianBasis {d : Nat} {A : DenseMat d} (h : A.IsHermitian) : OrthogonalBasis d where
  U := h.eigenvectorUnitary
  left := by
    simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  right := by
    simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary

theorem hermitian_spectral_witness {d : Nat} {A : DenseMat d} (h : A.IsHermitian) :
    A = spectralCompose (hermitianBasis h).U h.eigenvalues := by
  have hh := h.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, spectralCompose,hermitianBasis,Function.comp_def] using hh

/-- Defined on all matrices for convenience, but only the symmetric
restriction is differentiated. The arbitrary extension off that set is
not claimed differentiable. -/
noncomputable def spectralFunction {d : Nat} (f : ℝ → ℝ) (A : DenseMat d) : DenseMat d :=
  if h : A.IsHermitian then spectralCompose (hermitianBasis h).U (f ∘ h.eigenvalues) else 0

theorem spectral_function_witness {d : Nat} (f : ℝ → ℝ) {A : DenseMat d} (h : A.IsHermitian)
    (B : OrthogonalBasis d) (s : Vec d) (hs : A = spectralCompose B.U s) :
    spectralFunction f A = spectralCompose B.U (f ∘ s) := by
  rw [spectralFunction,dif_pos h]
  exact spectral_function_basis_independent _ _ _ _ _ ((hermitian_spectral_witness h).symm.trans hs)

theorem scalar_divdiff_continuous (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a : ℝ) :
    Continuous (scalarDivDiff f a) := by
  have he : scalarDivDiff f a = dslope f a := by
    funext x
    by_cases h : x = a
    · subst x; simp [scalarDivDiff,dslope_same]
    · rw [scalarDivDiff,if_neg (Ne.symm h),dslope_of_ne _ h,slope_def_field]
  rw [he]
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x = a
  · subst x; exact continuousAt_dslope_same.2 (hf a)
  · exact (continuousAt_dslope_of_ne hx).2 (hf x).continuousAt

/-- Finite collection of local continuity radii, with the dimension-zero
case covered by the empty set. -/
theorem finite_small_parameter {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (hm : ∀ i a b, 0 < b → b ≤ a → P i a → P i b) (h : ∀ i, ∃ a > 0, P i a) :
    ∃ a > 0, ∀ i,P i a := by
  classical
  have H (s : Finset ι) : ∃ a > 0, ∀ i ∈ s, P i a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | insert i s hi ih =>
      obtain ⟨a,ha,hA⟩ := h i
      obtain ⟨b,hb,hB⟩ := ih
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hm j a _ (lt_min ha hb) (min_le_left _ _) hA
      · exact hm j b _ (lt_min ha hb) (min_le_right _ _) (hB j hj)
  obtain ⟨a,ha,hA⟩ := H Finset.univ
  exact ⟨a,ha,fun i => hA i (Finset.mem_univ _)⟩

theorem finite_large_parameter {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (hm : ∀ i a b, a ≤ b → P i a → P i b) (h : ∀ i, ∃ a ≥ 0, P i a) :
    ∃ a ≥ 0, ∀ i,P i a := by
  classical
  have H (s : Finset ι) : ∃ a ≥ 0, ∀ i ∈ s, P i a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,le_rfl,by simp⟩
    | insert i s hi ih =>
      obtain ⟨a,ha,hA⟩ := h i
      obtain ⟨b,hb,hB⟩ := ih
      refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hm j a _ (le_max_left _ _) hA
      · exact hm j b _ (le_max_right _ _) (hB j hj)
  obtain ⟨a,ha,hA⟩ := H Finset.univ
  exact ⟨a,ha,fun i => hA i (Finset.mem_univ _)⟩

theorem spectral_dd_near {d : Nat} (s : Vec d) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (eta : ℝ) (he : 0 < eta) :
    ∃ delta > 0, ∀ i k : Fin d, ∀ x : ℝ, |x-s k| < delta →
      |scalarDivDiff f (s i) x-scalarDivDiff f (s i) (s k)| ≤ eta := by
  let P := fun (ik : Fin d × Fin d) (r : ℝ) => ∀ x : ℝ, |x-s ik.2| < r →
    |scalarDivDiff f (s ik.1) x-scalarDivDiff f (s ik.1) (s ik.2)| ≤ eta
  obtain ⟨r,hr,hP⟩ := finite_small_parameter P (fun ik a b hb hba ha x hx => ha x (hx.trans_le hba)) (by
    intro ik
    have hc := (scalar_divdiff_continuous f hf (s ik.1)).continuousAt (x := s ik.2)
    obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc eta he
    exact ⟨r,hr,fun x hx => le_of_lt (by simpa [Real.dist_eq] using h (by simpa [Real.dist_eq] using hx))⟩)
  exact ⟨r,hr,fun i k => hP (i,k)⟩

theorem spectral_dd_bounded {d : Nat} (s : Vec d) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (R : ℝ) :
    ∃ M ≥ 0, ∀ i k : Fin d, ∀ x : ℝ, |x| ≤ R →
      |scalarDivDiff f (s i) x-scalarDivDiff f (s i) (s k)| ≤ M := by
  let P := fun (ik : Fin d × Fin d) (M : ℝ) => ∀ x : ℝ, |x| ≤ R →
    |scalarDivDiff f (s ik.1) x-scalarDivDiff f (s ik.1) (s ik.2)| ≤ M
  obtain ⟨M,hM,hP⟩ := finite_large_parameter P (fun ik a b hab ha x hx => (ha x hx).trans hab) (by
    intro ik
    let g : ℝ → ℝ := fun x => |scalarDivDiff f (s ik.1) x-scalarDivDiff f (s ik.1) (s ik.2)|
    have hg : Continuous g := ( (scalar_divdiff_continuous f hf (s ik.1)).sub continuous_const).abs
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := g) (K := Set.Icc (-R) R) hg.continuousOn
    refine ⟨max M 0,le_max_right _ _,fun x hx => ?_⟩
    have hm : g x ≤ M := hM ⟨x,abs_le.mp hx,rfl⟩
    exact hm.trans (le_max_left _ _))
  exact ⟨M,hM,fun i k => hP (i,k)⟩

/-- Daleckii-Krein derivative for real symmetric matrices, proved via
mixed eigenbases and the scalar continuity of divided differences.
All repeated eigenvalues and spectral crossings are included. -/
theorem symmetric_spectral_hasFDerivWithinAt {d : Nat} (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (A : DenseMat d) (hA : A.IsHermitian) (B : OrthogonalBasis d) (s : Vec d) (hs : A = spectralCompose B.U s) :
    HasFDerivWithinAt (spectralFunction f) (spectralDifferential B s f) {X : DenseMat d | X.IsHermitian} A := by
  apply HasFDerivWithinAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro eps heps
  let eta := eps/((d : ℝ)^5+1)
  have he : 0 < eta := by dsimp [eta]; positivity
  have heta : (d : ℝ)^5*eta ≤ eps := by
    dsimp [eta]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (d : ℝ)^5+1)).2
    nlinarith only [heps]
  obtain ⟨delta,hd,hnear⟩ := spectral_dd_near s f hf eta he
  let R := (d : ℝ)^2*(‖A‖+1)
  obtain ⟨M,hM,hfar⟩ := spectral_dd_bounded s f hf R
  let rho := min 1 (eta*delta/(1+M*(d : ℝ)^2))
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hb : Metric.ball A rho ∈ 𝓝[{X : DenseMat d | X.IsHermitian}] A :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hrho)
  filter_upwards [self_mem_nhdsWithin,hb] with X hX hx
  change X.IsHermitian at hX
  have hclose : ‖X-A‖ < rho := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  let C := hermitianBasis hX
  let t := hX.eigenvalues
  have ht : X = spectralCompose C.U t := hermitian_spectral_witness hX
  have h1 : ‖X-A‖ ≤ 1 := hclose.le.trans (min_le_left _ _)
  have hnorm : ‖X‖ ≤ ‖A‖+1 := by
    have h := norm_add_le (X-A) A
    rw [sub_add_cancel] at h
    linarith
  have hspec (j : Fin d) : |t j| ≤ R := by
    have h := spectral_value_bound C t j
    rw [← ht] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hc : ‖X-A‖ ≤ eta*delta/(1+M*(d : ℝ)^2) := hclose.le.trans (min_le_right _ _)
  have hsmall : M*((d : ℝ)^2*‖X-A‖) ≤ eta*delta := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1+M*(d : ℝ)^2)).mp hc
    nlinarith only [hh,norm_nonneg (X-A)]
  have hrem := spectral_remainder_bound B C s t f eta delta M he.le hd hM
    (fun i k j => hnear i k (t j)) (fun i k j => hfar i k (t j) (hspec j)) (by rw [← hs,← ht]; exact hsmall)
  rw [← hs,← ht] at hrem
  rw [spectral_function_witness f hX C t ht,spectral_function_witness f hA B s hs]
  exact hrem.trans (mul_le_mul_of_nonneg_right heta (norm_nonneg _))

theorem softabs_symmetric_hasFDerivWithinAt {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (A : DenseMat d) (hA : A.IsHermitian) :
    HasFDerivWithinAt (spectralFunction (softAbs alpha))
      (spectralDifferential (hermitianBasis hA) hA.eigenvalues (softAbs alpha))
      {X : DenseMat d | X.IsHermitian} A :=
  symmetric_spectral_hasFDerivWithinAt _ (softAbs_differentiable alpha ha) A hA _ _ (hermitian_spectral_witness hA)

end AxiomInfer.RMHMC

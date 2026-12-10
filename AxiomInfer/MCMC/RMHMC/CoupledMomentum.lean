import AxiomInfer.MCMC.RMHMC.CoupledDenseBox
import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability
open scoped BigOperators Matrix.Norms.Elementwise

noncomputable def softAbsRoot (alpha x : ℝ) : ℝ := Real.sqrt (softAbs alpha x)

/-- A rational-friendly global lower bound for the scalar square root. -/
theorem softabs_root_lower (alpha x : ℝ) (ha : 0 < alpha) :
    1 / (1 + 2*alpha) ≤ softAbsRoot alpha x := by
  have hK : 0 < 1 + 2*alpha := by positivity
  have hsmall : 1 / (1 + 2*alpha) ≤ 1 := (div_le_iff₀ hK).2 (by linarith)
  have hp : 0 ≤ 1 / (1+2*alpha) := by positivity
  have hsq : (1/(1+2*alpha))^2 ≤ 1/(1+2*alpha) := by
    rw [pow_two]
    simpa using mul_le_mul_of_nonneg_left hsmall hp
  have hmass := (softAbs_global_bounds alpha x ha).1
  have hcomp : 1/(1+2*alpha) ≤ 1/(2*alpha) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact (Real.le_sqrt hp (softAbs_positive ha x).le).2 (hsq.trans (hcomp.trans hmass))

/-- No division by an eigenvalue gap or numerical eigenvectors is needed
for this conservative Lipschitz bound. -/
theorem softabs_root_lipschitz (alpha x y : ℝ) (ha : 0 < alpha) :
    |softAbsRoot alpha y-softAbsRoot alpha x| ≤ (1+2*alpha)* |y-x| := by
  let a := softAbsRoot alpha x
  let b := softAbsRoot alpha y
  have hK : 0 < 1+2*alpha := by positivity
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = softAbs alpha x := Real.sq_sqrt (softAbs_positive ha x).le
  have hb2 : b^2 = softAbs alpha y := Real.sq_sqrt (softAbs_positive ha y).le
  have hl : 1/(1+2*alpha) ≤ b+a := (softabs_root_lower alpha x ha).trans (by linarith)
  have hmul : 1 ≤ (1+2*alpha)*(b+a) := by
    have h := (div_le_iff₀ hK).mp hl
    simpa [mul_comm] using h
  have hprod : |b-a| * (b+a) = |softAbs alpha y-softAbs alpha x| := by
    rw [← abs_of_nonneg (add_nonneg hb0 ha0),← abs_mul]
    congr 1
    nlinarith only [ha2,hb2]
  change |b-a| ≤ _
  calc
    |b-a| = |b-a| * 1 := by ring
    _ ≤ |b-a| * ((1+2*alpha)*(b+a)) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
    _ = (1+2*alpha)* |softAbs alpha y-softAbs alpha x| := by rw [← hprod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (softabs_lipschitz alpha x y ha) hK.le

/-- Backward error of the symmetric square root of the actual metric.
The mixed-basis proof is valid across repeated eigenvalues. -/
theorem softabs_root_matrix_lipschitz {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (A X : DenseMat d) (hA : A.IsHermitian) (hX : X.IsHermitian) :
    ‖spectralFunction (softAbsRoot alpha) X-spectralFunction (softAbsRoot alpha) A‖ ≤
      (d : ℝ)^4*(1+2*alpha)*‖X-A‖ := by
  let B := hermitianBasis hA
  let C := hermitianBasis hX
  let s := hA.eigenvalues
  let t := hX.eigenvalues
  let R := spectralFunction (softAbsRoot alpha) X-spectralFunction (softAbsRoot alpha) A
  have hs : A = spectralCompose B.U s := hermitian_spectral_witness hA
  have ht : X = spectralCompose C.U t := hermitian_spectral_witness hX
  have hK : 0 ≤ 1+2*alpha := by positivity
  have hb : ‖B.U.transpose*R*C.U‖ ≤ (1+2*alpha)*((d : ℝ)^2*‖X-A‖) := by
    apply (Matrix.norm_le_iff (by positivity)).2
    intro i j
    rw [Real.norm_eq_abs]
    dsimp [R]
    rw [spectral_function_witness _ hX C t ht,spectral_function_witness _ hA B s hs,spectral_mixed_difference]
    simp only [Function.comp_apply,abs_mul]
    have he := (Matrix.norm_apply_le_norm (B.U.transpose*(X-A)*C.U) (i := i) (j := j)).trans (mixed_norm_bound B C (X-A))
    rw [Real.norm_eq_abs,hs,ht,spectral_mixed_difference,abs_mul] at he
    rw [← hs,← ht] at he
    calc
      |softAbsRoot alpha (t j)-softAbsRoot alpha (s i)| * |(B.U.transpose*C.U) i j| ≤
          ((1+2*alpha)* |t j-s i|)* |(B.U.transpose*C.U) i j| :=
        mul_le_mul_of_nonneg_right (softabs_root_lipschitz alpha (s i) (t j) ha) (abs_nonneg _)
      _ = (1+2*alpha)*(|t j-s i| * |(B.U.transpose*C.U) i j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hK
  calc
    ‖R‖ ≤ (d : ℝ)^2*‖B.U.transpose*R*C.U‖ := mixed_norm_recover B C R
    _ ≤ (d : ℝ)^2*((1+2*alpha)*((d : ℝ)^2*‖X-A‖)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem softabs_root_backward_error {d : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (A A0 : DenseMat d) (hA : A.IsHermitian) (hA0 : A0.IsHermitian) (delta : ℝ) (hd : 0 ≤ delta)
    (herr : ∀ i j, |A i j-A0 i j| ≤ delta) :
    ∀ i j, |spectralFunction (softAbsRoot alpha) A i j-spectralFunction (softAbsRoot alpha) A0 i j| ≤
      (d : ℝ)^4*(1+2*alpha)*delta := by
  have hn : ‖A-A0‖ ≤ delta := (Matrix.norm_le_iff hd).2 (fun i j => by simpa [Real.norm_eq_abs] using herr i j)
  intro i j
  have he := (Matrix.norm_apply_le_norm (spectralFunction (softAbsRoot alpha) A-spectralFunction (softAbsRoot alpha) A0) (i := i) (j := j)).trans
    (softabs_root_matrix_lipschitz alpha ha A0 A hA0 hA)
  exact (by simpa [Real.norm_eq_abs] using he : |spectralFunction (softAbsRoot alpha) A i j-spectralFunction (softAbsRoot alpha) A0 i j| ≤ (d : ℝ)^4*(1+2*alpha)*‖A-A0‖).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

/-- Construct the symmetric factor using the candidate's own spectral
matrix, then inflate for the checked whole-Hessian residual. -/
def denseRootBox {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (a : BoxMat d)
    (c : DenseSpectralCandidate d) : Option (BoxMat d) := do
  if spectralResidualCheck a c.basis c.values c.radius then
    let roots ← gatherOptions (fun i => (refinedPointMass alpha terms parts (c.values i)).bind (fun m => sqrtInterval m fuel))
    let m := boxMatMul bits (boxMatMul bits (pointMatrix c.basis) (diagonalBoxes roots)) (pointMatrix c.basis.transpose)
    return fun i j => inflate (m i j) ((d : ℚ)^4*(1+2*alpha)*c.radius)
  else none

theorem dense_root_box_sound {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (a : BoxMat d) (X : DenseMat d) (hx : matContains a X) (hH : X.IsHermitian)
    (c : DenseSpectralCandidate d) (o : BoxMat d) (ho : denseRootBox bits terms parts fuel alpha a c = some o) :
    matContains o (spectralFunction (softAbsRoot (alpha : ℝ)) X) := by
  unfold denseRootBox at ho
  split at ho
  next hc =>
    obtain ⟨B,hB,hd,hr⟩ := spectral_residual_sound a X hx c.basis c.values c.radius hc
    let s : Vec d := fun i => c.values i
    let X0 := spectralCompose B.U s
    have hH0 := spectral_compose_hermitian B.U s
    have hback := softabs_root_backward_error (alpha : ℝ) (by exact_mod_cast ha) X X0 hH hH0 (c.radius : ℝ) hd hr
    cases hm : gatherOptions (fun i => (refinedPointMass alpha terms parts (c.values i)).bind (fun m => sqrtInterval m fuel)) with
    | none => simp [hm] at ho
    | some roots =>
      simp [hm] at ho
      rw [← ho]
      have hmass (i : Fin d) : Contains (roots i).real (softAbsRoot (alpha : ℝ) (s i)) := by
        have hi := (gather_options_some _ roots).mp hm i
        cases hmi : refinedPointMass alpha terms parts (c.values i) with
        | none => simp [hmi] at hi
        | some m =>
          have hri : sqrtInterval m fuel = some (roots i) := by simpa [hmi] using hi
          exact sqrt_interval_sound _ _ _ _ (refined_point_mass_sound _ _ _ _ _ hmi) hri
      have hU : matContains (pointMatrix c.basis) B.U := by rw [hB]; exact fun i j => rat_point_sound (c.basis i j)
      have hUT : matContains (pointMatrix c.basis.transpose) B.U.transpose := fun i j => hU j i
      have hm0 := box_mat_mul_sound bits _ _ _ _ (box_mat_mul_sound bits _ _ _ _ hU (diagonal_boxes_sound roots _ hmass)) hUT
      intro i j
      apply inflate_sound _ _ _ _ (hm0 i j)
      have he := spectral_function_witness (softAbsRoot (alpha : ℝ)) hH0 B s rfl
      change |spectralFunction (softAbsRoot (alpha : ℝ)) X i j-spectralCompose B.U (softAbsRoot (alpha : ℝ) ∘ s) i j| ≤ (((d : ℚ)^4*(1+2*alpha)*c.radius : ℚ) : ℝ)
      rw [← he]
      push_cast
      exact hback i j
  next => simp at ho

noncomputable def coupledMomentumFactor {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d) : DenseMat d :=
  spectralFunction (softAbsRoot alpha) (coupledMatrix e q)

/-- The factor's product is exactly the model-derived covariance, not
an approximation to a different Gaussian. -/
theorem coupled_momentum_factor_product {d : Nat} (e : MultiPoly d) (alpha : ℝ) (ha : 0 < alpha) (q : Vec d) :
    coupledMomentumFactor e alpha q * (coupledMomentumFactor e alpha q).transpose = coupledMetric e alpha q := by
  let h : (coupledMatrix e q).IsHermitian := coupled_hessian_hermitian e q
  let B := hermitianBasis h
  let s := h.eigenvalues
  have hA : coupledMatrix e q = spectralCompose B.U s := hermitian_spectral_witness h
  unfold coupledMomentumFactor coupledMetric
  rw [spectral_function_witness _ h B s hA,spectral_function_witness _ h B s hA]
  let r : Vec d := softAbsRoot alpha ∘ s
  have hr : spectralCompose B.U r * (spectralCompose B.U r).transpose = spectralCompose B.U (softAbs alpha ∘ s) := by
    have ht : (spectralCompose B.U r).transpose = spectralCompose B.U r := by
      unfold spectralCompose
      simp [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc]
    rw [ht]
    have hd : Matrix.diagonal r * Matrix.diagonal r = Matrix.diagonal (softAbs alpha ∘ s) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (softAbs_positive ha (s i)).le
    unfold spectralCompose
    calc
      _ = B.U * Matrix.diagonal r * (B.U.transpose*B.U) * Matrix.diagonal r * B.U.transpose := by simp only [Matrix.mul_assoc]
      _ = B.U * (Matrix.diagonal r*Matrix.diagonal r) * B.U.transpose := by rw [B.left,Matrix.mul_one,Matrix.mul_assoc B.U]
      _ = _ := by rw [hd]
  exact hr

/-- The factor is derived from the model and the complete position box. -/
def coupledMomentumFactorBox {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (e : MultiPoly d)
    (qb : BoxVec d) (rs : List (Rotation d)) : Option (BoxMat d) :=
  let a := (coupledDerivativeBox e qb).hessian
  denseRootBox bits terms parts fuel alpha a (wholeBoxSpectralCandidate a rs)

theorem coupled_momentum_factor_box_sound {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (e : MultiPoly d) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q) (rs : List (Rotation d))
    (o : BoxMat d) (ho : coupledMomentumFactorBox bits terms parts fuel alpha e qb rs = some o) :
    matContains o (coupledMomentumFactor e (alpha : ℝ) q) :=
  dense_root_box_sound bits terms parts fuel alpha ha _ _ (coupled_derivative_box_sound e qb q hq).2.2.1
    (coupled_hessian_hermitian e q) _ o ho

noncomputable def coupledGeneratedMomentum {d : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d)
    (draws : Fin d → List (GaussianDraw ℝ)) : Option (Vec d) :=
  (generatedMomentum (fun _ => 1) draws).map (coupledMomentumFactor e alpha q).mulVec

/-- Sample the fixed standard-normal tape FIRST. Certified exhaustion is
independent of the metric. Numerical ambiguity is a separate outer none.
On success, the actual symmetric factor is applied to those same draws. -/
def coupledMomentumRefreshBox {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (e : MultiPoly d)
    (qb : BoxVec d) (rs : List (Rotation d)) (draws : Fin d → List (GaussianDraw RatInterval)) : Option (Option (BoxVec d)) := do
  match ← momentumBox terms parts fuel (fun _ => RatInterval.point 1) draws with
  | none => return none
  | some z =>
    let f ← coupledMomentumFactorBox bits terms parts fuel alpha e qb rs
    return some (matrixVector bits f z)

theorem coupled_momentum_refresh_box_sound {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ) (ha : 0 < alpha)
    (e : MultiPoly d) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q) (rot : List (Rotation d))
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i)) (out : Option (BoxVec d))
    (ho : coupledMomentumRefreshBox bits terms parts fuel alpha e qb rot bs = some out) :
    Option.Rel boxContains out (coupledGeneratedMomentum e (alpha : ℝ) q rs) := by
  unfold coupledMomentumRefreshBox at ho
  cases hg : momentumBox terms parts fuel (fun _ : Fin d => RatInterval.point 1) bs with
  | none => simp [hg] at ho
  | some v =>
    have hb := momentum_box_sound terms parts fuel (fun _ : Fin d => RatInterval.point 1) (fun _ => 1)
      (fun _ => by simpa using rat_point_sound (1 : ℚ)) bs rs hr v hg
    cases hR : generatedMomentum (fun _ : Fin d => 1) rs with
    | none =>
      rw [hR] at hb
      cases hb
      simp [hg] at ho
      rw [← ho,coupledGeneratedMomentum,hR]
      exact Option.Rel.none
    | some x =>
      rw [hR] at hb
      cases hb with
      | some hx =>
        rename_i z
        cases hf : coupledMomentumFactorBox bits terms parts fuel alpha e qb rot with
        | none => simp [hg,hf] at ho
        | some f =>
          simp [hg,hf] at ho
          rw [← ho,coupledGeneratedMomentum,hR]
          exact Option.Rel.some (matrix_vector_sound bits _ _ _ _
            (coupled_momentum_factor_box_sound bits terms parts fuel alpha ha e qb q hq rot f hf) hx)

end AxiomInfer.RMHMC

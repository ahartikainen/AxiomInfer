import AxIRootProvider
import AxiomInfer.MCMC.RMHMC.CoupledMomentum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.Probability
open scoped BigOperators Matrix.Norms.Elementwise

/-- Canonical symmetric square root of the same model's SoftAbs metric.
The approximate spectral guess is never used as the exact Gaussian factor. -/
noncomputable def providerMomentumFactor {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) : DenseMat d :=
  spectralFunction (softAbsRoot (s.alpha : ℝ)) (negativeHessian s.bound q)

/-- The factor's product is exactly the model-derived covariance, not
an approximation to a different Gaussian. -/
theorem provider_momentum_factor_product {d : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    providerMomentumFactor s q * (providerMomentumFactor s q).transpose = s.metric q := by
  let h : (negativeHessian s.bound q).IsHermitian := s.hessianSymmetric q
  let B := hermitianBasis h
  let vals := h.eigenvalues
  have hA : negativeHessian s.bound q = spectralCompose B.U vals := hermitian_spectral_witness h
  unfold providerMomentumFactor SoftAbsProvider.metric denseSoftAbsMetric
  rw [spectral_function_witness _ h B vals hA,spectral_function_witness _ h B vals hA]
  let r : Vec d := softAbsRoot (s.alpha : ℝ) ∘ vals
  have hr : spectralCompose B.U r * (spectralCompose B.U r).transpose = spectralCompose B.U (softAbs (s.alpha : ℝ) ∘ vals) := by
    have ht : (spectralCompose B.U r).transpose = spectralCompose B.U r := by
      unfold spectralCompose
      simp [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc]
    rw [ht]
    have hd : Matrix.diagonal r * Matrix.diagonal r = Matrix.diagonal (softAbs (s.alpha : ℝ) ∘ vals) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (softAbs_positive (by exact_mod_cast s.positive) (vals i)).le
    unfold spectralCompose
    calc
      _ = B.U * Matrix.diagonal r * (B.U.transpose*B.U) * Matrix.diagonal r * B.U.transpose := by simp only [Matrix.mul_assoc]
      _ = B.U * (Matrix.diagonal r*Matrix.diagonal r) * B.U.transpose := by rw [B.left,Matrix.mul_one,Matrix.mul_assoc B.U]
      _ = _ := by rw [hd]
  exact hr


/-- Reuse the provider's whole-box Hessian and checked spectral residual. -/
def providerMomentumFactorBox {d : Nat} (c : RMRootConfig d) (qb : BoxVec d) : Option (BoxMat d) := do
  if c.alpha ≤ 0 then none else do
    let b ← c.evaluate qb
    let g := c.guess b.negativeHessian
    denseRootBox c.bits c.terms c.parts c.fuel c.alpha b.negativeHessian ⟨g.basis,g.values,g.radius⟩

theorem provider_momentum_factor_box_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (out : BoxMat d) (ho : providerMomentumFactorBox c qb = some out) :
    matContains out (providerMomentumFactor s q) := by
  obtain ⟨ha,E,he⟩ := hc
  unfold providerMomentumFactorBox at ho
  rw [ha,he] at ho
  simp only [not_le.mpr s.positive,ite_false] at ho
  cases hb : E.eval qb with
  | none => simp [hb] at ho
  | some b =>
    have hs := E.sound qb q b hq hb
    simp only [hb,Option.bind_some] at ho
    exact dense_root_box_sound c.bits c.terms c.parts c.fuel s.alpha s.positive _ _ hs.2.2.1
      (s.hessianSymmetric q) _ out ho

noncomputable def providerGeneratedMomentum {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) (draws : Fin d → List (GaussianDraw ℝ)) : Option (Vec d) :=
  (generatedMomentum (fun _ => 1) draws).map (providerMomentumFactor s q).mulVec

/-- Generate standard normals before evaluating the metric. Only a certified
exhaustion of the fixed tape can yield inner none; failures stay outer none. -/
def providerMomentumRefreshBox {d : Nat} (c : RMRootConfig d) (qb : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) : Option (Option (BoxVec d)) := do
  match ← momentumBox c.terms c.parts c.fuel (fun _ => RatInterval.point 1) draws with
  | none => return none
  | some z =>
    let f ← providerMomentumFactorBox c qb
    return some (matrixVector c.bits f z)

theorem provider_momentum_refresh_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (qb : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i)) (out : Option (BoxVec d))
    (ho : providerMomentumRefreshBox c qb bs = some out) :
    Option.Rel boxContains out (providerGeneratedMomentum s q rs) := by
  unfold providerMomentumRefreshBox at ho
  cases hg : momentumBox c.terms c.parts c.fuel (fun _ : Fin d => RatInterval.point 1) bs with
  | none => simp [hg] at ho
  | some v =>
    have hb := momentum_box_sound c.terms c.parts c.fuel (fun _ : Fin d => RatInterval.point 1) (fun _ => 1)
      (fun _ => by simpa using rat_point_sound (1 : ℚ)) bs rs hr v hg
    cases hR : generatedMomentum (fun _ : Fin d => 1) rs with
    | none =>
      rw [hR] at hb
      cases hb
      simp [hg] at ho
      rw [← ho,providerGeneratedMomentum,hR]
      exact Option.Rel.none
    | some x =>
      rw [hR] at hb
      cases hb with
      | some hx =>
        rename_i z
        cases hf : providerMomentumFactorBox c qb with
        | none => simp [hg,hf] at ho
        | some f =>
          simp [hg,hf] at ho
          rw [← ho,providerGeneratedMomentum,hR]
          exact Option.Rel.some (matrix_vector_sound c.bits _ _ _ _
            (provider_momentum_factor_box_sound s c hc qb q hq f hf) hx)

end AxiomInfer.Provider

import AxiomInfer.MCMC.RMHMC.DenseSpectral
import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.Probability AxiomInfer.HMC
open MeasureTheory ProbabilityTheory

/-- Factor of the position-dependent metric; an eigenbasis is required
only at the current position. It need not vary differentiably with q. -/
noncomputable def denseMomentumFactor {d : Nat} (U : DenseMat d) (s : Vec d) : DenseMat d :=
  U * Matrix.diagonal (fun i => Real.sqrt (s i))

theorem dense_momentum_factor_product {d : Nat} (U : DenseMat d) (s : Vec d)
    (hs : ∀ i, 0 ≤ s i) : denseMomentumFactor U s * (denseMomentumFactor U s).transpose = spectralCompose U s := by
  unfold denseMomentumFactor spectralCompose
  rw [Matrix.transpose_mul,Matrix.diagonal_transpose]
  have he : Matrix.diagonal (fun i => Real.sqrt (s i)) * Matrix.diagonal (fun i => Real.sqrt (s i)) = Matrix.diagonal s := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← pow_two,Real.sq_sqrt (hs i)]
  calc
    _ = U * (Matrix.diagonal (fun i => Real.sqrt (s i)) * Matrix.diagonal (fun i => Real.sqrt (s i))) * U.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

noncomputable def denseGeneratedMomentum {d : Nat} (U : DenseMat d) (s : Vec d)
    (draws : Fin d → List (GaussianDraw ℝ)) : Option (Vec d) :=
  (generatedMomentum s draws).map U.mulVec

/-- Normalized diagonal Gaussian refresh, rotated by the orthogonal
basis. Outer none is numerical ambiguity, inner none genuine exhaustion. -/
def denseMomentumBox {d : Nat} (p terms parts fuel : Nat)
    (basis : Fin d → Fin d → RatInterval) (s : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) : Option (Option (BoxVec d)) :=
  (momentumBox terms parts fuel s draws).map (Option.map (matrixVector p basis))

theorem dense_momentum_box_sound {d : Nat} (p terms parts fuel : Nat)
    (basis : Fin d → Fin d → RatInterval) (s : BoxVec d) (U : DenseMat d) (v : Vec d)
    (hU : ∀ i j, Contains (basis i j).real (U i j)) (hv : boxContains s v)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i)) (out : Option (BoxVec d))
    (h : denseMomentumBox p terms parts fuel basis s bs = some out) :
    Option.Rel boxContains out (denseGeneratedMomentum U v rs) := by
  unfold denseMomentumBox at h
  cases hg : momentumBox terms parts fuel s bs with
  | none => simp [hg] at h
  | some a =>
    have hb := momentum_box_sound terms parts fuel s v hv bs rs hr a hg
    simp [hg] at h
    rw [← h]
    cases hR : generatedMomentum v rs with
    | none =>
      rw [hR] at hb
      cases hb
      rw [denseGeneratedMomentum,hR]
      exact Option.Rel.none
    | some x =>
      rw [hR] at hb
      cases hb with
      | some hx =>
        rw [denseGeneratedMomentum,hR]
        exact Option.Rel.some (matrix_vector_sound p _ _ _ _ hU hx)

/-- Exact transformed product law. Its factor product is the target dense
metric. Identification with a Lebesgue density for the dense conditional
kernel (including measurability in position) is a separate obligation. -/
theorem dense_momentum_pushforward {d : Nat} (m : DiagonalMass d) (U : DenseMat d) :
    ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (scaleGaussian m.variance)).map U.mulVec =
      (momentumLaw (diagonalVelocity m) (diagonalNormalizer m)).map U.mulVec := by
  rw [generated_momentum_law]

end AxiomInfer.RMHMC

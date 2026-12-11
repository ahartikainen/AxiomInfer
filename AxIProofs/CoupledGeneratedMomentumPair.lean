import AxiomInfer.MCMC.RMHMC.CoupledInvariant
import AxiomInfer.MCMC.RMHMC.GuardedRefresh
import AxIProofs.CoupledCappedLawDefinitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

/-- Connect the signed uniforms used by the numerical generator to the
same fixed capped pair tape used in the invariant probability law. -/
theorem coupled_generated_momentum_pair {d k : Nat} (e : MultiPoly d) (alpha : ℝ) (q : Vec d)
    (rs : Fin d → Fin k → GaussianDraw ℝ) (hr : ∀ i j, ValidGaussianDraw (rs i j)) :
    coupledGeneratedMomentum e alpha q (fun i => List.ofFn (rs i)) =
      if rawPairs rs ∈ allGaussianSuccess d k then some (coupledPairMomentum e alpha q (rawPairs rs)) else none := by
  classical
  let m : DiagonalMass d := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  have hm := raw_momentum_pair_eq m rs hr
  have hv : (fun i => (m.variance i : ℝ)) = fun _ : Fin d => 1 := by funext i; simp [m]
  rw [hv] at hm
  unfold coupledGeneratedMomentum
  rw [hm]
  by_cases h : rawPairs rs ∈ allGaussianSuccess d k
  · have hp : pairMomentum m (rawPairs rs) = fun i => firstGaussianValue k (rawPairs rs i) := by
      funext i
      simp [pairMomentum,scaleGaussian,m]
    simp [h,hp,coupledPairMomentum]
  · simp [h]

end AxiomInfer.RMHMC

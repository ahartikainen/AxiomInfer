import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
import AxIProofs.PartialGuardedPrecisionFinite
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

theorem partial_guarded_precision_ae {d : Nat} (E : Nat → Phase (BoxVec d) → Option RatInterval)
    (a b : Nat → Phase (BoxVec d)) (u : ℝ → Nat → RatInterval) (A B : Nat → RatInterval)
    (probe : Nat → Option (Option (Phase (BoxVec d)))) (y z : ℝ)
    (hp : (∀ᶠ p in atTop, probe p = some none) ∨
      ((∀ᶠ p in atTop, probe p = some (some (b p))) ∧
       (∀ᶠ p in atTop, E p (a p) = some (A p)) ∧ (∀ᶠ p in atTop, E p (b p) = some (B p))))
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r))
    (ha : TighteningScalar A y) (hb : TighteningScalar B z) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∃ k p out,
      guardedPrecisionSearch (fun p => partialGuardedFinish (E p) (a p) (u r p) (probe p))
        (List.range (k+1)) = some (p,out) := by
  filter_upwards [hu,log_uniform_no_tie (min 0 (y-z))] with r hr hne
  exact partial_guarded_precision_finite E a b (u r) A B probe (Real.log r) y z hp hr ha hb hne

end AxiomInfer.RMHMC

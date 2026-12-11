import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

theorem partial_guarded_excluded_eventually {d : Nat} (E : Nat → Phase (BoxVec d) → Option RatInterval)
    (a : Nat → Phase (BoxVec d)) (u : Nat → RatInterval) (probe : Nat → Option (Option (Phase (BoxVec d))))
    (h : ∀ᶠ p in atTop, probe p = some none) :
    ∀ᶠ p in atTop, partialGuardedFinish (E p) (a p) (u p) (probe p) = some (a p) := by
  filter_upwards [h] with p hp
  simp [hp,partialGuardedFinish]

end AxiomInfer.RMHMC

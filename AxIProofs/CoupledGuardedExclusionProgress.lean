import AxIProofs.CoupledGuardedRunDefinitions
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

theorem coupled_guarded_exclusion_progress {d : Nat} (c : Nat → CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (plan : Nat → FixedBranchPlan d) (O : Nat → Phase (BoxVec d) → Option Bool)
    (a : Nat → Phase (BoxVec d)) (u : Nat → RatInterval)
    (h : ∀ᶠ p in atTop, coupledGuardedProposalBox (c p) e eps n (plan p) (O p) (a p) = some none) :
    ∀ᶠ p in atTop, coupledGuardedTransitionBox (c p) e eps n (plan p) (O p) (a p) (u p) = some (a p) := by
  filter_upwards [h] with p hp
  simp [coupledGuardedTransitionBox,partialGuardedFinish,hp]

end AxiomInfer.RMHMC

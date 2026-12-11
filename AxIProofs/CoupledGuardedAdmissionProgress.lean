import AxIProofs.CoupledGuardedRunDefinitions
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

theorem coupled_guarded_admission_progress {d : Nat} (c : Nat → CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (plan : Nat → FixedBranchPlan d) (O : Nat → Phase (BoxVec d) → Option Bool)
    (a b : Nat → Phase (BoxVec d)) (u A B : Nat → RatInterval) (x y z : ℝ)
    (hp : ∀ᶠ p in atTop, coupledGuardedProposalBox (c p) e eps n (plan p) (O p) (a p) = some (some (b p)))
    (hA : ∀ᶠ p in atTop, coupledConfigEnergy (c p) e (a p) = some (A p))
    (hB : ∀ᶠ p in atTop, coupledConfigEnergy (c p) e (b p) = some (B p))
    (hu : TighteningScalar u x) (ha : TighteningScalar A y) (hb : TighteningScalar B z) (hne : x ≠ min 0 (y-z)) :
    ∀ᶠ p in atTop, (coupledGuardedTransitionBox (c p) e eps n (plan p) (O p) (a p) (u p)).isSome = true := by
  exact partial_guarded_admitted_eventually (fun p => coupledConfigEnergy (c p) e) a b u A B
    (fun p => coupledGuardedProposalBox (c p) e eps n (plan p) (O p) (a p)) x y z hp hA hB hu ha hb hne

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.AutomaticRoot

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

abbrev RootSearch (d : Nat) := BoxVec d → BoxVec d → List (RootCandidate d)
abbrev RootJacobian (d : Nat) := BoxVec d → BoxVec d → BoxVec d → Option (Fin d → Fin d → RatInterval)

/-- Root candidates and whole-domain Jacobian oracles are separate from
force and velocity. All these inputs are checked against the exact
implicit equations by the refinement theorem below. -/
structure AutomaticPlans (d : Nat) where
  kickCandidates : RootSearch d
  driftCandidates : RootSearch d
  kickJacobian : RootJacobian d
  driftJacobian : RootJacobian d

def automaticImplicitOps {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (plans : AutomaticPlans d) : BoxImplicitOps d where
  kick := fun q m => (automaticRoot (boxKickMap p eps F q m) (plans.kickJacobian q m) (plans.kickCandidates q m)).map Prod.snd
  drift := fun q r => (automaticRoot (boxDriftMap p eps V q r) (plans.driftJacobian q r) (plans.driftCandidates q r)).map Prod.snd
  force := F

/-- The selected candidate must be valid for every real point in its
input boxes. A successful search only certifies a local root; this
contract ties it to a fixed exact reference whose roots are unique. -/
def AutomaticJacobianValid {d : Nat} (map : Vec d → Vec d → Vec d → Vec d)
    (J : RootJacobian d) : Prop :=
  ∀ a b x y, boxContains a x → boxContains b y →
    ∃ D : Vec d → Vec d →L[ℝ] Vec d,
      (∀ r, HasFDerivAt (map x y) (D r) r) ∧ JacobianOracle (D) (J a b)

/-- A successful automatic kick and drift search refine the exact
root oracles. No manually pre-certified RootPlan is required. -/
theorem automatic_implicit_refines {d : Nat} (p : Nat) (eps : ℚ) (o : ImplicitOps d)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (plans : AutomaticPlans d)
    (hF : RootOracle o.force F) (hV : RootOracle o.velocity V)
    (hk : AutomaticJacobianValid (kickMap o.force (eps : ℝ)) plans.kickJacobian)
    (hd : AutomaticJacobianValid (driftMap o.velocity (eps : ℝ)) plans.driftJacobian) :
    BoxImplicitRefines o (eps : ℝ) (automaticImplicitOps p eps F V plans) := by
  refine ⟨?_,?_,hF⟩
  · intro a b x y out ha hb ho
    change (automaticRoot (boxKickMap p eps F a b) (plans.kickJacobian a b) (plans.kickCandidates a b)).map Prod.snd = some out at ho
    obtain ⟨D,hD,hJ⟩ := hk a b x y ha hb
    cases hr : automaticRoot (boxKickMap p eps F a b) (plans.kickJacobian a b) (plans.kickCandidates a b) with
    | none => simp [hr] at ho
    | some res =>
      have he : res.2 = out := by simpa [hr] using ho
      obtain ⟨r,⟨hrfix,hrb⟩,_⟩ := automatic_root_sound (kickMap o.force (eps : ℝ) x y) D _ _
        (fun c e u hc hh => box_kick_map_sound p eps o.force F hF a b c e x y u ha hb hc hh) hJ hD _ res.1 res.2 hr
      have heq : r.val = o.kickRoot (eps : ℝ) x y := by
        apply o.kick_unique
        intro i
        exact (congrFun hrfix i).symm
      rwa [heq,he] at hrb
  · intro a b x y out ha hb ho
    change (automaticRoot (boxDriftMap p eps V a b) (plans.driftJacobian a b) (plans.driftCandidates a b)).map Prod.snd = some out at ho
    obtain ⟨D,hD,hJ⟩ := hd a b x y ha hb
    cases hr : automaticRoot (boxDriftMap p eps V a b) (plans.driftJacobian a b) (plans.driftCandidates a b) with
    | none => simp [hr] at ho
    | some res =>
      have he : res.2 = out := by simpa [hr] using ho
      obtain ⟨r,⟨hrfix,hrb⟩,_⟩ := automatic_root_sound (driftMap o.velocity (eps : ℝ) x y) D _ _
        (fun c e u hc hh => box_drift_map_sound p eps o.velocity V hV a b c e x y u ha hb hc hh) hJ hD _ res.1 res.2 hr
      have heq : r.val = o.driftRoot (eps : ℝ) x y := by
        apply o.drift_unique
        intro i
        exact (congrFun hrfix i).symm
      rwa [heq,he] at hrb

/-- The entire automatic search, multi-step trajectory and acceptance
comparison refine the same exact transition, with the original draw.
A failed search is None; it never becomes a rejection. -/
theorem automatic_trajectory_sound {d : Nat} (p n : Nat) (eps : ℚ) (o : ImplicitOps d)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (plans : AutomaticPlans d)
    (hF : RootOracle o.force F) (hV : RootOracle o.velocity V)
    (hk : AutomaticJacobianValid (kickMap o.force (eps : ℝ)) plans.kickJacobian)
    (hd : AutomaticJacobianValid (driftMap o.velocity (eps : ℝ)) plans.driftJacobian)
    (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → RatInterval) (hE : EnergyOracle H E)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (u : RatInterval) (ur : ℝ)
    (ha : phaseContains a z) (hu : Contains u.real ur)
    (ho : boxRiemannianTransition p n eps (automaticImplicitOps p eps F V plans) E a u = some out) :
    phaseContains out (riemannianReference n (eps : ℝ) o H z ur) :=
  box_riemannian_transition_sound p n eps o _ (automatic_implicit_refines p eps o F V plans hF hV hk hd) H E hE a out z u ur ha hu ho

end AxiomInfer.RMHMC

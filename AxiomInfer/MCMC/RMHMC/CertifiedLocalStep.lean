import AxiomInfer.MCMC.RMHMC.LocalImplicitStep

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC

structure RootPlan (d : Nat) where
  domain : BoxVec d
  image : BoxVec d
  jacobian : Fin d → Fin d → RatInterval
  contraction : ℚ
  iterations : Nat

/-- The plan's numerical data are checked by certifiedPicard. The semantic
oracle obligations concern every real point in its initial domain. -/
def RootPlan.Valid {d : Nat} (plan : RootPlan d) (F : Vec d → Vec d) : Prop :=
  ∃ D : Vec d → Vec d →L[ℝ] Vec d,
    (∀ x ∈ rootDomain plan.domain, boxContains plan.image (F x)) ∧
    (∀ x ∈ rootDomain plan.domain, HasFDerivAt F (D x) x) ∧
    (∀ x ∈ rootDomain plan.domain, ∀ i j,
      Contains (plan.jacobian i j).real (D x (Pi.single j (1 : ℝ)) i))

def runRootPlan {d : Nat} (plan : RootPlan d) (B : BoxVec d → Option (BoxVec d)) : Option (BoxVec d) :=
  certifiedPicard plan.domain plan.image plan.jacobian plan.contraction B plan.iterations

theorem run_root_plan_sound {d : Nat} (plan : RootPlan d) (F : Vec d → Vec d)
    (B : BoxVec d → Option (BoxVec d)) (h : plan.Valid F)
    (hB : ∀ a b x, boxContains a x → B a = some b → boxContains b (F x))
    (out : BoxVec d) (ho : runRootPlan plan B = some out) :
    ∃! y : {x // x ∈ rootDomain plan.domain}, F y.val = y.val ∧ boxContains out y.val := by
  obtain ⟨D,hi,hd,hj⟩ := h
  exact certified_picard_root _ _ _ _ F D B _ hi hd hj hB out ho

/-- Actual numerical implicit stages, with plans selected before each
solve. A failed certificate propagates None rather than a rejected move. -/
def certifiedLocalStep {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (kp : RootPlan d)
    (dp : BoxVec d → RootPlan d) (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) := do
  let r ← runRootPlan kp (boxKickMap p eps F a.1 a.2)
  let q ← runRootPlan (dp r) (boxDriftMap p eps V a.1 r)
  let f ← F q r
  return (q,boxAdd p r (boxScale (fun _ => -(eps/2)) f))

theorem certified_local_step_sound {d : Nat} (p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (F V : BoxVec d → BoxVec d → Option (BoxVec d))
    (hF : RootOracle force F) (hV : RootOracle velocity V) (kp : RootPlan d) (dp : BoxVec d → RootPlan d)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (hk : kp.Valid (kickMap force (eps : ℝ) z.1 z.2))
    (hd : ∀ r rr, boxContains r rr → (dp r).Valid (driftMap velocity (eps : ℝ) z.1 rr))
    (ho : certifiedLocalStep p eps F V kp dp a = some out) :
    ∃ s : LocalStep force velocity (eps : ℝ) z, phaseContains out s.output := by
  unfold certifiedLocalStep at ho
  cases hr : runRootPlan kp (boxKickMap p eps F a.1 a.2) with
  | none => simp [hr] at ho
  | some r =>
    obtain ⟨rr,⟨hrr,hrb⟩,_⟩ := run_root_plan_sound kp _ _ hk
      (fun x b y hy hb => box_kick_map_sound p eps force F hF a.1 a.2 x b z.1 z.2 y ha.1 ha.2 hy hb) r hr
    cases hq : runRootPlan (dp r) (boxDriftMap p eps V a.1 r) with
    | none => simp [hr,hq] at ho
    | some q =>
      obtain ⟨qr,⟨hqr,hqb⟩,_⟩ := run_root_plan_sound (dp r) _ _ (hd r rr.val hrb)
        (fun x b y hy hb => box_drift_map_sound p eps velocity V hV a.1 r x b z.1 rr.val y ha.1 hrb hy hb) q hq
      cases hf : F q r with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        have hfb := hF q r qr.val rr.val f hqb hrb hf
        simp [hr,hq,hf] at ho
        rw [← ho]
        refine ⟨⟨rr.val,qr.val,hrr,hqr⟩,hqb,?_⟩
        have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hfb
        have hadd := box_add_sound p _ _ _ _ hrb hs
        intro i
        convert hadd i using 1
        simp only [LocalStep.output,Pi.add_apply,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
        ring

theorem local_step_global_reference {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : Phase (Vec d))
    (s : LocalStep o.force o.velocity eps z) : s.output = generalizedStep o eps z := by
  have hr : s.half = o.kickRoot eps z.1 z.2 := by
    apply o.kick_unique
    intro i
    exact (congrFun s.kick i).symm
  have hq : s.position = o.driftRoot eps z.1 s.half := by
    apply o.drift_unique
    intro i
    exact (congrFun s.drift i).symm
  simp [LocalStep.output,generalizedStep,hq,hr]

/-- Under the existing global reference's uniqueness contract, no
additional root-oracle assumption is needed to refine generalizedStep. -/
theorem certified_local_step_refines {d : Nat} (p : Nat) (eps : ℚ) (o : ImplicitOps d)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (hF : RootOracle o.force F) (hV : RootOracle o.velocity V)
    (kp : RootPlan d) (dp : BoxVec d → RootPlan d) (a out : Phase (BoxVec d)) (z : Phase (Vec d))
    (ha : phaseContains a z) (hk : kp.Valid (kickMap o.force (eps : ℝ) z.1 z.2))
    (hd : ∀ r rr, boxContains r rr → (dp r).Valid (driftMap o.velocity (eps : ℝ) z.1 rr))
    (ho : certifiedLocalStep p eps F V kp dp a = some out) :
    phaseContains out (generalizedStep o (eps : ℝ) z) := by
  obtain ⟨s,hs⟩ := certified_local_step_sound p eps o.force o.velocity F V hF hV kp dp a out z ha hk hd ho
  rwa [local_step_global_reference o _ _ s] at hs

end AxiomInfer.RMHMC

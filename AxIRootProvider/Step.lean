import AxIRootProvider.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

def rmAutomaticKick {d : Nat} (c : RMRootConfig d) (eps : ℚ)
    (q p : BoxVec d) (radii : List ℚ) (iterations : Nat) : Option (RootPlan d × BoxVec d) :=
  searchAutomaticRoot (boxKickMap c.bits eps c.force q p) (rmKickJacobian c eps q p) iterations p radii

def rmAutomaticDrift {d : Nat} (c : RMRootConfig d) (eps : ℚ)
    (q r : BoxVec d) (radii : List ℚ) (iterations : Nat) : Option (RootPlan d × BoxVec d) :=
  searchAutomaticRoot (boxDriftMap c.bits eps c.velocity q r) (rmDriftJacobian c eps q r) iterations q radii

theorem rm_automatic_kick_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (eps : ℚ) (q p : BoxVec d) (x y : Vec d)
    (hx : boxContains q x) (hy : boxContains p y) (radii : List ℚ) (iterations : Nat)
    (plan : RootPlan d) (out : BoxVec d) (ho : rmAutomaticKick c eps q p radii iterations = some (plan,out)) :
    ∃! r : {r // r ∈ rootDomain plan.domain}, kickMap s.force (eps : ℝ) x y r.val = r.val ∧ boxContains out r.val := by
  obtain ⟨D,hD,hJ⟩ := rm_kick_jacobian_valid s c hc eps q p x y hx hy
  exact search_automatic_root_sound (kickMap s.force (eps : ℝ) x y) D _ _
    (fun a b r hr hb => box_kick_map_sound c.bits eps _ _ (rm_config_force_sound s c hc) q p a b x y r hx hy hr hb)
    hJ hD iterations p radii plan out ho

theorem rm_automatic_drift_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (eps : ℚ) (q r : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains r y)
    (radii : List ℚ) (iterations : Nat) (plan : RootPlan d) (out : BoxVec d)
    (ho : rmAutomaticDrift c eps q r radii iterations = some (plan,out)) :
    ∃! q' : {q' // q' ∈ rootDomain plan.domain}, driftMap s.velocity (eps : ℝ) x y q'.val = q'.val ∧ boxContains out q'.val := by
  obtain ⟨D,hD,hJ⟩ := rm_drift_jacobian_valid s c hc hmetric eps q r x y hx hy
  exact search_automatic_root_sound (driftMap s.velocity (eps : ℝ) x y) D _ _
    (fun a b z hz hb => box_drift_map_sound c.bits eps _ _ (rm_config_velocity_sound s c hc) q r a b x y z hx hy hz hb)
    hJ hD iterations q radii plan out ho

structure RMAutomaticStepBox (d : Nat) where
  kickPlan : RootPlan d
  driftPlan : RootPlan d
  half : BoxVec d
  output : Phase (BoxVec d)

/-- The only search inputs are radius budgets and iteration limits.
Failed spectral certification, contraction or Picard evaluation is None,
not an MH rejection and not a substitute root. -/
def rmAutomaticStep {d : Nat} (c : RMRootConfig d) (eps : ℚ) (kickRadii driftRadii : List ℚ)
    (iterations : Nat) (a : Phase (BoxVec d)) : Option (RMAutomaticStepBox d) := do
  let r ← rmAutomaticKick c eps a.1 a.2 kickRadii iterations
  let q ← rmAutomaticDrift c eps a.1 r.2 driftRadii iterations
  let f ← c.force q.2 r.2
  return ⟨r.1,q.1,r.2,(q.2,boxAdd c.bits r.2 (boxScale (fun _ => -(eps/2)) f))⟩

theorem rm_automatic_step_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℚ)
    (kr dr : List ℚ) (iterations : Nat) (a : Phase (BoxVec d)) (out : RMAutomaticStepBox d)
    (z : Phase (Vec d)) (hz : phaseContains a z) (ho : rmAutomaticStep c eps kr dr iterations a = some out) :
    ∃ step : LocalStep s.force s.velocity (eps : ℝ) z, boxContains out.half step.half ∧
      step.half ∈ rootDomain out.kickPlan.domain ∧ step.position ∈ rootDomain out.driftPlan.domain ∧
      phaseContains out.output step.output := by
  unfold rmAutomaticStep at ho
  cases hr : rmAutomaticKick c eps a.1 a.2 kr iterations with
  | none => simp [hr] at ho
  | some r =>
    obtain ⟨rr,⟨hrr,hrb⟩,_⟩ := rm_automatic_kick_sound s c hc eps a.1 a.2 z.1 z.2 hz.1 hz.2 kr iterations r.1 r.2 hr
    cases hq : rmAutomaticDrift c eps a.1 r.2 dr iterations with
    | none => simp [hr,hq] at ho
    | some q =>
      obtain ⟨qr,⟨hqr,hqb⟩,_⟩ := rm_automatic_drift_sound s c hc hmetric eps a.1 r.2 z.1 rr.val hz.1 hrb dr iterations q.1 q.2 hq
      cases hf : c.force q.2 r.2 with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        have hfb := rm_config_force_sound s c hc q.2 r.2 qr.val rr.val f hqb hrb hf
        simp [hr,hq,hf] at ho
        rw [← ho]
        refine ⟨⟨rr.val,qr.val,hrr,hqr⟩,hrb,rr.property,qr.property,hqb,?_⟩
        have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hfb
        have hadd := box_add_sound c.bits _ _ _ _ hrb hs
        intro i
        convert hadd i using 1
        simp only [LocalStep.output,Pi.add_apply,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
        ring

end AxiomInfer.Provider

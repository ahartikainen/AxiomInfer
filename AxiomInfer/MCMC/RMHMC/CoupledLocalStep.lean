import AxiomInfer.MCMC.RMHMC.CoupledImplicitJacobian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

/-- Use only candidate regions and numerical budgets as input. The image
and Jacobian certificates are evaluated directly from the coupled polynomial. -/
def coupledKickRoot {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ)
    (q p : BoxVec d) (cs : List (RootCandidate d)) : Option (RootPlan d × BoxVec d) :=
  automaticRoot (boxKickMap c.bits eps (coupledConfigForce c e) q p)
    (coupledKickJacobianBox c e eps q p) cs

def coupledDriftRoot {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ)
    (q r : BoxVec d) (cs : List (RootCandidate d)) : Option (RootPlan d × BoxVec d) :=
  automaticRoot (boxDriftMap c.bits eps (coupledConfigVelocity c e) q r)
    (coupledDriftJacobianBox c e eps q r) cs

theorem coupled_kick_root_sound {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) (ha : 0 < c.alpha)
    (q p : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains p y)
    (cs : List (RootCandidate d)) (plan : RootPlan d) (out : BoxVec d)
    (ho : coupledKickRoot c e eps q p cs = some (plan,out)) :
    ∃! r : {r // r ∈ rootDomain plan.domain}, kickMap (coupledDenseForce e (c.alpha : ℝ)) eps x y r.val = r.val ∧ boxContains out r.val := by
  obtain ⟨D,hD,hJ⟩ := coupled_kick_jacobian_valid c e eps ha q p x y hx hy
  exact automatic_root_sound (kickMap (coupledDenseForce e (c.alpha : ℝ)) (eps : ℝ) x y) D
    (boxKickMap c.bits eps (coupledConfigForce c e) q p) (coupledKickJacobianBox c e eps q p)
    (fun a b r hr hb => box_kick_map_sound c.bits eps _ _ (coupled_config_force_oracle c e ha) q p a b x y r hx hy hr hb)
    hJ hD cs plan out ho

theorem coupled_drift_root_sound {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) (ha : 0 < c.alpha)
    (q r : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains r y)
    (cs : List (RootCandidate d)) (plan : RootPlan d) (out : BoxVec d)
    (ho : coupledDriftRoot c e eps q r cs = some (plan,out)) :
    ∃! q' : {q' // q' ∈ rootDomain plan.domain}, driftMap (coupledDenseVelocity e (c.alpha : ℝ)) eps x y q'.val = q'.val ∧ boxContains out q'.val := by
  obtain ⟨D,hD,hJ⟩ := coupled_drift_jacobian_valid c e eps ha q r x y hx hy
  exact automatic_root_sound (driftMap (coupledDenseVelocity e (c.alpha : ℝ)) (eps : ℝ) x y) D
    (boxDriftMap c.bits eps (coupledConfigVelocity c e) q r) (coupledDriftJacobianBox c e eps q r)
    (fun a b z hz hb => box_drift_map_sound c.bits eps _ _ (coupled_config_velocity_oracle c e ha) q r a b x y z hx hy hz hb)
    hJ hD cs plan out ho

structure CoupledLocalStepBox (d : Nat) where
  kickPlan : RootPlan d
  driftPlan : RootPlan d
  half : BoxVec d
  output : Phase (BoxVec d)

/-- One complete model-derived generalized leapfrog step. Candidates may
fail certification; this returns None rather than a numerical substitute. -/
def coupledLocalStep {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ)
    (kc dc : List (RootCandidate d)) (a : Phase (BoxVec d)) : Option (CoupledLocalStepBox d) := do
  let r ← coupledKickRoot c e eps a.1 a.2 kc
  let q ← coupledDriftRoot c e eps a.1 r.2 dc
  let f ← coupledConfigForce c e q.2 r.2
  return ⟨r.1,q.1,r.2,(q.2,boxAdd c.bits r.2 (boxScale (fun _ => -(eps/2)) f))⟩

theorem coupled_local_step_sound {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (eps : ℚ) (ha : 0 < c.alpha)
    (kc dc : List (RootCandidate d)) (a : Phase (BoxVec d)) (out : CoupledLocalStepBox d) (z : Phase (Vec d))
    (hz : phaseContains a z) (ho : coupledLocalStep c e eps kc dc a = some out) :
    ∃ s : LocalStep (coupledDenseForce e (c.alpha : ℝ)) (coupledDenseVelocity e (c.alpha : ℝ)) eps z, boxContains out.half s.half ∧ s.half ∈ rootDomain out.kickPlan.domain ∧
      s.position ∈ rootDomain out.driftPlan.domain ∧ phaseContains out.output s.output := by
  unfold coupledLocalStep at ho
  cases hr : coupledKickRoot c e eps a.1 a.2 kc with
  | none => simp [hr] at ho
  | some r =>
    obtain ⟨rr,⟨hrr,hrb⟩,_⟩ := coupled_kick_root_sound c e eps ha a.1 a.2 z.1 z.2 hz.1 hz.2 kc r.1 r.2 hr
    cases hq : coupledDriftRoot c e eps a.1 r.2 dc with
    | none => simp [hr,hq] at ho
    | some q =>
      obtain ⟨qr,⟨hqr,hqb⟩,_⟩ := coupled_drift_root_sound c e eps ha a.1 r.2 z.1 rr.val hz.1 hrb dc q.1 q.2 hq
      cases hf : coupledConfigForce c e q.2 r.2 with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        have hfb := coupled_config_force_oracle c e ha q.2 r.2 qr.val rr.val f hqb hrb hf
        simp [hr,hq,hf] at ho
        rw [← ho]
        refine ⟨⟨rr.val,qr.val,hrr,hqr⟩,hrb,rr.property,qr.property,hqb,?_⟩
        have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hfb
        have hadd := box_add_sound c.bits _ _ _ _ hrb hs
        intro i
        convert hadd i using 1
        simp only [LocalStep.output,Pi.add_apply,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
        ring

/-- Partial energy oracle; failures remain explicit. -/
def coupledConfigEnergy {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (a : Phase (BoxVec d)) : Option RatInterval :=
  (coupledConfigPhase c e a.1 a.2).map CoupledDensePhaseBox.energy

theorem coupled_config_energy_sound {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d) (ha : 0 < c.alpha)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (hz : phaseContains a z) (o : RatInterval)
    (ho : coupledConfigEnergy c e a = some o) : Contains o.real (coupledDenseEnergy e (c.alpha : ℝ) z.1 z.2) := by
  unfold coupledConfigEnergy at ho
  cases h : coupledConfigPhase c e a.1 a.2 with
  | none => simp [h] at ho
  | some m =>
    simp [h] at ho
    rw [← ho]
    exact (coupled_dense_phase_box_sound c.bits c.terms c.parts c.fuel c.alpha ha e a.1 a.2 z.1 z.2 hz.1 hz.2 c.rotations m h).2.2.2.2.2.2

end AxiomInfer.RMHMC

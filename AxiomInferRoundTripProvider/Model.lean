import AxIRootProvider
import AxiomInferRoundTripProvider.Trace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

theorem rm_automatic_kick_certificate {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (eps : ℚ) (q p : BoxVec d) (x y : Vec d)
    (hx : boxContains q x) (hy : boxContains p y) (radii : List ℚ) (iterations : Nat)
    (plan : RootPlan d) (out : BoxVec d) (ho : rmAutomaticKick c eps q p radii iterations = some (plan,out)) :
    plan.Valid (kickMap s.force (eps : ℝ) x y) ∧
      localContractCheck plan.domain plan.image plan.jacobian plan.contraction = true := by
  obtain ⟨D,hD,hJ⟩ := rm_kick_jacobian_valid s c hc eps q p x y hx hy
  exact search_automatic_root_certificate (kickMap s.force (eps : ℝ) x y) D _ _
    (fun a b r hr hb => box_kick_map_sound c.bits eps _ _ (rm_config_force_sound s c hc) q p a b x y r hx hy hr hb)
    hJ hD iterations p radii plan out ho

theorem rm_automatic_drift_certificate {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q)
    (eps : ℚ) (q r : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains r y)
    (radii : List ℚ) (iterations : Nat) (plan : RootPlan d) (out : BoxVec d)
    (ho : rmAutomaticDrift c eps q r radii iterations = some (plan,out)) :
    plan.Valid (driftMap s.velocity (eps : ℝ) x y) ∧
      localContractCheck plan.domain plan.image plan.jacobian plan.contraction = true := by
  obtain ⟨D,hD,hJ⟩ := rm_drift_jacobian_valid s c hc hmetric eps q r x y hx hy
  exact search_automatic_root_certificate (driftMap s.velocity (eps : ℝ) x y) D _ _
    (fun a b z hz hb => box_drift_map_sound c.bits eps _ _ (rm_config_velocity_sound s c hc) q r a b x y z hx hy hz hb)
    hJ hD iterations q radii plan out ho

/-- The selected exact step comes with semantic certificates for both
returned plans, evaluated at that very step's exact input and half momentum. -/
theorem rm_automatic_step_certified {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℚ)
    (kr dr : List ℚ) (iterations : Nat) (a : Phase (BoxVec d)) (out : RMAutomaticStepBox d)
    (z : Phase (Vec d)) (hz : phaseContains a z) (ho : rmAutomaticStep c eps kr dr iterations a = some out) :
    ∃ step : LocalStep s.force s.velocity (eps : ℝ) z, boxContains out.half step.half ∧
      step.half ∈ rootDomain out.kickPlan.domain ∧ step.position ∈ rootDomain out.driftPlan.domain ∧
      phaseContains out.output step.output ∧
      out.kickPlan.Valid (kickMap s.force (eps : ℝ) z.1 z.2) ∧
      out.driftPlan.Valid (driftMap s.velocity (eps : ℝ) z.1 step.half) := by
  obtain ⟨step,hh,hk,hd,hs⟩ := rm_automatic_step_sound s c hc hmetric eps kr dr iterations a out z hz ho
  unfold rmAutomaticStep at ho
  cases hr : rmAutomaticKick c eps a.1 a.2 kr iterations with
  | none => simp [hr] at ho
  | some r =>
    cases hq : rmAutomaticDrift c eps a.1 r.2 dr iterations with
    | none => simp [hr,hq] at ho
    | some q =>
      cases hf : c.force q.2 r.2 with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        simp [hr,hq,hf] at ho
        rw [← ho] at hh hk hd hs ⊢
        refine ⟨step,hh,hk,hd,hs,?_,?_⟩
        · exact (rm_automatic_kick_certificate s c hc eps a.1 a.2 z.1 z.2 hz.1 hz.2 kr iterations r.1 r.2 hr).1
        · exact (rm_automatic_drift_certificate s c hc hmetric eps a.1 r.2 z.1 step.half hz.1 hh
            dr iterations q.1 q.2 hq).1

/-- Reverse at negative step size from the entire certified forward output.
The old roots must lie inside the reverse uniqueness domains. Failure to
certify either direction is numerical failure, not an MH rejection. -/
def rmAutomaticRoundTrip {d : Nat} (c : RMRootConfig d) (eps : ℚ) (kr dr : List ℚ)
    (iterations : Nat) (a : Phase (BoxVec d)) : Option (RMAutomaticStepBox d × RMAutomaticStepBox d) := do
  let f ← rmAutomaticStep c eps kr dr iterations a
  let r ← rmAutomaticStep c (-eps) kr dr iterations f.output
  if reverseDomainCheck f.half a.1 r.kickPlan r.driftPlan then some (f,r) else none

/-- A successful round trip encloses an exact forward step and its
actual inverse. In particular the reverse intermediate momentum is the
same as the forward one, not merely close to it. -/
theorem rm_automatic_round_trip_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℚ)
    (kr dr : List ℚ) (iterations : Nat) (a : Phase (BoxVec d)) (f r : RMAutomaticStepBox d)
    (z : Phase (Vec d)) (hz : phaseContains a z)
    (ho : rmAutomaticRoundTrip c eps kr dr iterations a = some (f,r)) :
    ∃ step : LocalStep s.force s.velocity (eps : ℝ) z,
      ∃ back : LocalStep s.force s.velocity (-(eps : ℝ)) step.output,
        back.output = z ∧ phaseContains f.output step.output ∧ phaseContains r.output z ∧
        back.half = step.half ∧ back.position = z.1 := by
  unfold rmAutomaticRoundTrip at ho
  cases hf : rmAutomaticStep c eps kr dr iterations a with
  | none => simp [hf] at ho
  | some forward =>
    cases hr : rmAutomaticStep c (-eps) kr dr iterations forward.output with
    | none => simp [hf,hr] at ho
    | some reverse =>
      by_cases hcheck : reverseDomainCheck forward.half a.1 reverse.kickPlan reverse.driftPlan = true
      · simp [hf,hr,hcheck] at ho
        obtain ⟨rfl,rfl⟩ := ho
        obtain ⟨step,hh,_,_,hs,_,_⟩ := rm_automatic_step_certified s c hc hmetric eps kr dr iterations a forward z hz hf
        have hback := rm_automatic_step_certified s c hc hmetric (-eps) kr dr iterations forward.output reverse step.output hs hr
        rw [Rat.cast_neg] at hback
        obtain ⟨back,_,hk,hd,hb,hkv,hdv⟩ := hback
        obtain ⟨he,hp,ht⟩ := automatic_reverse_pair_sound step back forward.half a.1 reverse.kickPlan reverse.driftPlan
          hh hz.1 hk hd hkv hdv hcheck
        exact ⟨step,back,ht,hs,ht ▸ hb,he,hp⟩
      · simp [hf,hr,hcheck] at ho

structure RMMatchedTrace (d : Nat) where
  output : Phase (BoxVec d)
  steps : List (RMAutomaticStepBox d × RMAutomaticStepBox d)

/-- Finite forward trajectory with one certified reverse witness for
every step. The stored reverse certificates are evaluated on each
forward enclosure, not on newly widened reverse numerical boxes. -/
def rmAutomaticMatchedRun {d : Nat} (c : RMRootConfig d) (eps : ℚ) (kr dr : List ℚ)
    (iterations : Nat) : Nat → Phase (BoxVec d) → Option (RMMatchedTrace d)
  | 0,a => some ⟨a,[]⟩
  | n+1,a => do
    let pair ← rmAutomaticRoundTrip c eps kr dr iterations a
    let rest ← rmAutomaticMatchedRun c eps kr dr iterations n pair.1.output
    return ⟨rest.output,pair::rest.steps⟩

/-- Each accepted output encloses an exact finite matched trajectory.
The exact reverse trajectory exists by composing the local inverse
witnesses in reverse order. No global branch policy is assumed. -/
theorem rm_automatic_matched_run_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℚ)
    (kr dr : List ℚ) (iterations n : Nat) (a : Phase (BoxVec d)) (out : RMMatchedTrace d)
    (z : Phase (Vec d)) (hz : phaseContains a z)
    (ho : rmAutomaticMatchedRun c eps kr dr iterations n a = some out) :
    out.steps.length = n ∧ ∃ y : Phase (Vec d), phaseContains out.output y ∧
      MatchedLocalRun s.force s.velocity (eps : ℝ) n z y := by
  induction n generalizing a out z with
  | zero =>
    simp [rmAutomaticMatchedRun] at ho
    rw [← ho]
    exact ⟨rfl,z,hz,.nil z⟩
  | succ n ih =>
    cases hp : rmAutomaticRoundTrip c eps kr dr iterations a with
    | none => simp [rmAutomaticMatchedRun,hp] at ho
    | some pair =>
      cases hr : rmAutomaticMatchedRun c eps kr dr iterations n pair.1.output with
      | none => simp [rmAutomaticMatchedRun,hp,hr] at ho
      | some rest =>
        obtain ⟨step,back,hback,hstep,_,_,_⟩ := rm_automatic_round_trip_sound s c hc hmetric eps kr dr iterations a pair.1 pair.2 z hz hp
        obtain ⟨hlen,y,hy,ht⟩ := ih pair.1.output rest step.output hstep hr
        simp [rmAutomaticMatchedRun,hp,hr] at ho
        rw [← ho]
        exact ⟨congrArg (· + 1) hlen,y,hy,.cons step back hback ht⟩

theorem rm_automatic_matched_run_inverse {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hmetric : ∀ q, DifferentiableAt ℝ s.metric q) (eps : ℚ)
    (kr dr : List ℚ) (iterations n : Nat) (a : Phase (BoxVec d)) (out : RMMatchedTrace d)
    (z : Phase (Vec d)) (hz : phaseContains a z)
    (ho : rmAutomaticMatchedRun c eps kr dr iterations n a = some out) :
    out.steps.length = n ∧ ∃ y : Phase (Vec d), phaseContains out.output y ∧
      LocalSignedRun s.force s.velocity (eps : ℝ) n z y ∧
      LocalSignedRun s.force s.velocity (-(eps : ℝ)) n y z := by
  obtain ⟨hlen,y,hy,h⟩ := rm_automatic_matched_run_sound s c hc hmetric eps kr dr iterations n a out z hz ho
  exact ⟨hlen,y,hy,matched_local_run_forward h,matched_local_run_backward h⟩

end AxiomInfer.Provider

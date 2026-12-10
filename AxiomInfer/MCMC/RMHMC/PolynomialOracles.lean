import AxiomInfer.MCMC.RMHMC.PolynomialHamiltonian
import AxiomInfer.MCMC.RMHMC.AutomaticTrajectory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped BigOperators

/-- Collect all coordinate certificates; one failed coordinate means the
whole evaluation is unresolved. -/
def collectCoordinates {d : Nat} {A : Type} (f : Fin d → Option A) : Option (Fin d → A) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

theorem collect_coordinates_sound {d : Nat} {A : Type} (f : Fin d → Option A) (v : Fin d → A)
    (h : collectCoordinates f = some v) : ∀ i, f i = some (v i) := by
  unfold collectCoordinates at h
  split at h
  next hf =>
    rw [← Option.some.inj h]
    exact fun i => (Option.some_get (hf i)).symm
  next => contradiction

def polynomialForceBox {d : Nat} (e : SeparablePolynomial d) (alpha : ℚ) (terms parts : Nat)
    (q r : BoxVec d) : Option (BoxVec d) :=
  collectCoordinates (fun i => (polynomialPhaseBox (e i) alpha terms parts (q i) (r i)).map ScalarPhaseBox.force)

def polynomialVelocityBox {d : Nat} (e : SeparablePolynomial d) (alpha : ℚ) (terms parts : Nat)
    (q r : BoxVec d) : Option (BoxVec d) :=
  collectCoordinates (fun i => (polynomialPhaseBox (e i) alpha terms parts (q i) (r i)).map ScalarPhaseBox.velocity)

theorem polynomial_force_oracle {d : Nat} (e : SeparablePolynomial d) (alpha : ℚ) (terms parts : Nat) :
    RootOracle (polynomialForce e alpha) (polynomialForceBox e alpha terms parts) := by
  intro q r x y o hx hy ho i
  have h := collect_coordinates_sound _ _ ho i
  cases hm : polynomialPhaseBox (e i) alpha terms parts (q i) (r i) with
  | none => simp [hm] at h
  | some m =>
    have he : m.force = o i := by simpa [hm] using h
    rw [← he]
    exact (polynomial_phase_box_sound _ _ _ _ _ _ _ _ (hx i) (hy i) _ hm).2.1

theorem polynomial_velocity_oracle {d : Nat} (e : SeparablePolynomial d) (alpha : ℚ) (terms parts : Nat) :
    RootOracle (polynomialVelocity e alpha) (polynomialVelocityBox e alpha terms parts) := by
  intro q r x y o hx hy ho i
  have h := collect_coordinates_sound _ _ ho i
  cases hm : polynomialPhaseBox (e i) alpha terms parts (q i) (r i) with
  | none => simp [hm] at h
  | some m =>
    have he : m.velocity = o i := by simpa [hm] using h
    rw [← he]
    exact (polynomial_phase_box_sound _ _ _ _ _ _ _ _ (hx i) (hy i) _ hm).2.2.1

def polynomialEnergyBox {d : Nat} (e : SeparablePolynomial d) (alpha : ℚ) (bits terms parts fuel : Nat)
    (a : Phase (BoxVec d)) : Option RatInterval := do
  let v ← collectCoordinates (fun i => polynomialScalarEnergyBox (e i) alpha terms parts fuel (a.1 i) (a.2 i))
  return vectorSum bits d v

theorem polynomial_energy_box_sound {d : Nat} (e : SeparablePolynomial d) (alpha : ℚ) (bits terms parts fuel : Nat)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (o : RatInterval)
    (ha : phaseContains a z) (ho : polynomialEnergyBox e alpha bits terms parts fuel a = some o) :
    Contains o.real (polynomialEnergy e alpha z) := by
  unfold polynomialEnergyBox at ho
  cases hv : collectCoordinates (fun i => polynomialScalarEnergyBox (e i) alpha terms parts fuel (a.1 i) (a.2 i)) with
  | none => simp [hv] at ho
  | some v =>
    simp [hv] at ho
    rw [← ho]
    exact vector_sum_sound _ _ _ _ (fun i => polynomial_scalar_energy_box_sound _ _ _ _ _ _ _ _ _
      (ha.1 i) (ha.2 i) _ (collect_coordinates_sound _ _ hv i))

/-- Both implicit Jacobians are diagonal, and share the same mixed
Hamiltonian derivative. The kick sign and drift sign differ. -/
def polynomialJacobianBox {d : Nat} (e : SeparablePolynomial d) (alpha scale : ℚ) (terms parts : Nat)
    (q r : BoxVec d) : Option (Fin d → Fin d → RatInterval) := do
  let v ← collectCoordinates (fun i => (polynomialPhaseBox (e i) alpha terms parts (q i) (r i)).map ScalarPhaseBox.cross)
  return fun i j => if i = j then (RatInterval.point scale).mul (v i) else RatInterval.point 0

noncomputable def polynomialJacobian {d : Nat} (e : SeparablePolynomial d) (alpha scale : ℝ) (q r : Vec d) : Vec d →L[ℝ] Vec d :=
  coordinateLinear (fun i => scale * polyCross (e i) alpha (q i) (r i))

theorem polynomial_jacobian_box_sound {d : Nat} (e : SeparablePolynomial d) (alpha scale : ℚ) (terms parts : Nat)
    (q r : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains r y)
    (o : Fin d → Fin d → RatInterval) (ho : polynomialJacobianBox e alpha scale terms parts q r = some o) :
    ∀ i j, Contains (o i j).real (polynomialJacobian e alpha scale x y (Pi.single j (1 : ℝ)) i) := by
  unfold polynomialJacobianBox at ho
  cases hv : collectCoordinates (fun i => (polynomialPhaseBox (e i) alpha terms parts (q i) (r i)).map ScalarPhaseBox.cross) with
  | none => simp [hv] at ho
  | some v =>
    simp [hv] at ho
    rw [← ho]
    intro i j
    rw [polynomialJacobian, coordinate_linear_apply]
    by_cases h : i = j
    · subst j
      simp only [ite_true, Pi.single_eq_same, mul_one]
      have hi := collect_coordinates_sound _ _ hv i
      cases hm : polynomialPhaseBox (e i) alpha terms parts (q i) (r i) with
      | none => simp [hm] at hi
      | some m =>
        have he : m.cross = v i := by simpa [hm] using hi
        rw [← he]
        exact rat_mul_sound _ _ _ _ (rat_point_sound scale)
          (polynomial_phase_box_sound _ _ _ _ _ _ _ _ (hx i) (hy i) _ hm).2.2.2
    · simpa [h] using (rat_point_sound (0 : ℚ))

theorem polynomial_kick_derivative {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℝ) (ha : 0 < alpha)
    (q p r : Vec d) : HasFDerivAt (kickMap (polynomialForce e alpha) eps q p)
      (polynomialJacobian e alpha (-(eps/2)) q r) r := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (polynomial_force_momentum_derivative (e i) alpha (q i) (r i) ha).const_mul (-(eps/2))
  have hs := h.const_add (p i)
  have hh := hs.comp_hasFDerivAt r (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt
  convert hh using 1
  · funext x
    simp [kickMap,polynomialForce]
    <;> ring

theorem polynomial_drift_derivative {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℝ) (ha : 0 < alpha)
    (q r x : Vec d) : HasFDerivAt (driftMap (polynomialVelocity e alpha) eps q r)
      (polynomialJacobian e alpha (eps/2) x r) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (polynomial_velocity_position_derivative (e i) alpha (x i) (r i) ha).const_mul (eps/2)
  have hs := h.const_add (q i + eps/2*polynomialVelocity e alpha q r i)
  have hh := hs.comp_hasFDerivAt x (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt
  convert hh using 1
  · funext y
    simp [driftMap,polynomialVelocity]
    <;> ring

def polynomialKickJacobian {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (terms parts : Nat) : RootJacobian d :=
  fun q _ r => polynomialJacobianBox e alpha (-(eps/2)) terms parts q r

def polynomialDriftJacobian {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (terms parts : Nat) : RootJacobian d :=
  fun _ r x => polynomialJacobianBox e alpha (eps/2) terms parts x r

theorem polynomial_kick_jacobian_valid {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (ha : 0 < alpha) (terms parts : Nat) :
    AutomaticJacobianValid (kickMap (polynomialForce e alpha) eps) (polynomialKickJacobian e alpha eps terms parts) := by
  intro a b x y hx hy
  have ha' : (0 : ℝ) < alpha := by exact_mod_cast ha
  refine ⟨fun r => polynomialJacobian e alpha (-(eps/2)) x r, fun r => polynomial_kick_derivative e alpha eps ha' x y r, ?_⟩
  intro c o r hr ho
  have h := polynomial_jacobian_box_sound e alpha (-(eps/2)) terms parts a c x r hx hr o ho
  push_cast at h
  exact h

theorem polynomial_drift_jacobian_valid {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (ha : 0 < alpha) (terms parts : Nat) :
    AutomaticJacobianValid (driftMap (polynomialVelocity e alpha) eps) (polynomialDriftJacobian e alpha eps terms parts) := by
  intro a b x y hx hy
  have ha' : (0 : ℝ) < alpha := by exact_mod_cast ha
  refine ⟨fun r => polynomialJacobian e alpha (eps/2) r y, fun r => polynomial_drift_derivative e alpha eps ha' x y r, ?_⟩
  intro c o r hr ho
  have h := polynomial_jacobian_box_sound e alpha (eps/2) terms parts c b r y hr hy o ho
  push_cast at h
  exact h

/-- Use only candidate regions and numerical budgets as input. The image
and Jacobian certificates are evaluated directly from the polynomial. -/
def polynomialKickRoot {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (bits terms parts : Nat)
    (q p : BoxVec d) (cs : List (RootCandidate d)) : Option (RootPlan d × BoxVec d) :=
  automaticRoot (boxKickMap bits eps (polynomialForceBox e alpha terms parts) q p)
    (polynomialKickJacobian e alpha eps terms parts q p) cs

def polynomialDriftRoot {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (bits terms parts : Nat)
    (q r : BoxVec d) (cs : List (RootCandidate d)) : Option (RootPlan d × BoxVec d) :=
  automaticRoot (boxDriftMap bits eps (polynomialVelocityBox e alpha terms parts) q r)
    (polynomialDriftJacobian e alpha eps terms parts q r) cs

theorem polynomial_kick_root_sound {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (ha : 0 < alpha)
    (bits terms parts : Nat) (q p : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains p y)
    (cs : List (RootCandidate d)) (plan : RootPlan d) (out : BoxVec d)
    (ho : polynomialKickRoot e alpha eps bits terms parts q p cs = some (plan,out)) :
    ∃! r : {r // r ∈ rootDomain plan.domain}, kickMap (polynomialForce e alpha) eps x y r.val = r.val ∧ boxContains out r.val := by
  obtain ⟨D,hD,hJ⟩ := polynomial_kick_jacobian_valid e alpha eps ha terms parts q p x y hx hy
  exact automatic_root_sound _ D _ _
    (fun c b r hr hb => box_kick_map_sound bits eps _ _ (polynomial_force_oracle e alpha terms parts) q p c b x y r hx hy hr hb)
    hJ hD cs plan out ho

theorem polynomial_drift_root_sound {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (ha : 0 < alpha)
    (bits terms parts : Nat) (q r : BoxVec d) (x y : Vec d) (hx : boxContains q x) (hy : boxContains r y)
    (cs : List (RootCandidate d)) (plan : RootPlan d) (out : BoxVec d)
    (ho : polynomialDriftRoot e alpha eps bits terms parts q r cs = some (plan,out)) :
    ∃! q' : {q' // q' ∈ rootDomain plan.domain}, driftMap (polynomialVelocity e alpha) eps x y q'.val = q'.val ∧ boxContains out q'.val := by
  obtain ⟨D,hD,hJ⟩ := polynomial_drift_jacobian_valid e alpha eps ha terms parts q r x y hx hy
  exact automatic_root_sound _ D _ _
    (fun c b z hz hb => box_drift_map_sound bits eps _ _ (polynomial_velocity_oracle e alpha terms parts) q r c b x y z hx hy hz hb)
    hJ hD cs plan out ho

/-- One complete model-derived generalized leapfrog step. Candidates may
fail certification; this returns None rather than a numerical substitute. -/
def polynomialLocalStep {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (bits terms parts : Nat)
    (kc dc : List (RootCandidate d)) (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) := do
  let r ← polynomialKickRoot e alpha eps bits terms parts a.1 a.2 kc
  let q ← polynomialDriftRoot e alpha eps bits terms parts a.1 r.2 dc
  let f ← polynomialForceBox e alpha terms parts q.2 r.2
  return (q.2,boxAdd bits r.2 (boxScale (fun _ => -(eps/2)) f))

theorem polynomial_local_step_sound {d : Nat} (e : SeparablePolynomial d) (alpha eps : ℚ) (ha : 0 < alpha)
    (bits terms parts : Nat) (kc dc : List (RootCandidate d)) (a out : Phase (BoxVec d)) (z : Phase (Vec d))
    (hz : phaseContains a z) (ho : polynomialLocalStep e alpha eps bits terms parts kc dc a = some out) :
    ∃ s : LocalStep (polynomialForce e alpha) (polynomialVelocity e alpha) eps z, phaseContains out s.output := by
  unfold polynomialLocalStep at ho
  cases hr : polynomialKickRoot e alpha eps bits terms parts a.1 a.2 kc with
  | none => simp [hr] at ho
  | some r =>
    obtain ⟨rr,⟨hrr,hrb⟩,_⟩ := polynomial_kick_root_sound e alpha eps ha bits terms parts a.1 a.2 z.1 z.2 hz.1 hz.2 kc r.1 r.2 hr
    cases hq : polynomialDriftRoot e alpha eps bits terms parts a.1 r.2 dc with
    | none => simp [hr,hq] at ho
    | some q =>
      obtain ⟨qr,⟨hqr,hqb⟩,_⟩ := polynomial_drift_root_sound e alpha eps ha bits terms parts a.1 r.2 z.1 rr.val hz.1 hrb dc q.1 q.2 hq
      cases hf : polynomialForceBox e alpha terms parts q.2 r.2 with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        have hfb := polynomial_force_oracle e alpha terms parts q.2 r.2 qr.val rr.val f hqb hrb hf
        simp [hr,hq,hf] at ho
        rw [← ho]
        refine ⟨⟨rr.val,qr.val,hrr,hqr⟩,hqb,?_⟩
        have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hfb
        have hadd := box_add_sound bits _ _ _ _ hrb hs
        intro i
        convert hadd i using 1
        simp only [LocalStep.output,Pi.add_apply,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
        ring

end AxiomInfer.RMHMC

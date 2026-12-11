import AxIRMProvider.Metric
import AxiomInfer.MCMC.RMHMC.CertifiedLocalStep

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.Provider

open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics
open scoped BigOperators Matrix.Norms.Elementwise

structure RMDerivativeBox (d : Nat) where
  logDensity : RatInterval
  gradient : BoxVec d
  negativeHessian : BoxMat d
  third : Fin d → BoxMat d

/-- The box provider must enclose all derivatives of the SAME model at
EVERY point in the box. Failed evaluation remains explicit. -/
structure RMBoxEvaluator {d : Nat} {model : Model d} (s : SoftAbsProvider model) where
  eval : BoxVec d → Option (RMDerivativeBox d)
  sound : ∀ a q b, boxContains a q → eval a = some b →
    Contains b.logDensity.real (model.logDensity q) ∧
    boxContains b.gradient (s.bound.oracle.eval q) ∧
    matContains b.negativeHessian (negativeHessian s.bound q) ∧
    (∀ i, matContains (b.third i) (s.third q i))

structure RMSpectralGuess (d : Nat) where
  basis : RatMat d
  values : Fin d → ℚ
  radius : ℚ

structure RMPhaseBox (d : Nat) where
  force : BoxVec d
  velocity : BoxVec d
  logdet : RatInterval
  energy : RatInterval

/-- No reliance on an unchecked approximate eigenbasis. The existing
spectral residual and positive determinant checks gate the result. The
coarse derivative bound may be too wide for a root solve; no success is
invented in that case. -/
def rmPhaseBox {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ)
    (E : BoxVec d → Option (RMDerivativeBox d)) (guess : BoxMat d → RMSpectralGuess d)
    (q p : BoxVec d) : Option (RMPhaseBox d) := do
  if alpha ≤ 0 then none else
    let b ← E q
    let c := guess b.negativeHessian
    let fv ← approximateForceBox bits terms parts fuel alpha c.radius b.negativeHessian c.basis c.values b.gradient p b.third
    let H := (b.logDensity.neg.add (fv.2.mul (RatInterval.point (1/2)))).add
      ((vectorDot bits p fv.1.2).mul (RatInterval.point (1/2)))
    return ⟨fv.1.1,fv.1.2,fv.2,H⟩

theorem rm_phase_box_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (E : RMBoxEvaluator s) (guess : BoxMat d → RMSpectralGuess d) (bits terms parts fuel : Nat)
    (qb pb : BoxVec d) (q p : Vec d) (hq : boxContains qb q) (hp : boxContains pb p)
    (out : RMPhaseBox d) (ho : rmPhaseBox bits terms parts fuel s.alpha E.eval guess qb pb = some out) :
    boxContains out.force (s.force q p) ∧ boxContains out.velocity (s.velocity q p) ∧
    Contains out.logdet.real (s.metricOps.logDet q) ∧ Contains out.energy.real (energy model s.metricOps (q,p)) := by
  unfold rmPhaseBox at ho
  simp only [not_le.mpr s.positive, ite_false] at ho
  cases he : E.eval qb with
  | none => simp [he] at ho
  | some b =>
    have hb := E.sound qb q b hq he
    let c := guess b.negativeHessian
    rw [he] at ho
    change (approximateForceBox bits terms parts fuel s.alpha c.radius b.negativeHessian c.basis c.values
      b.gradient pb b.third).bind _ = some out at ho
    cases hf : approximateForceBox bits terms parts fuel s.alpha c.radius b.negativeHessian c.basis c.values
      b.gradient pb b.third with
    | none => simp [hf] at ho
    | some fv =>
      simp [hf] at ho
      rw [← ho]
      have hs := approximate_force_box_sound bits terms parts fuel s.alpha c.radius s.positive b.negativeHessian
        (negativeHessian s.bound q) hb.2.2.1 (s.hessianSymmetric q) c.basis c.values b.gradient pb
        (s.bound.oracle.eval q) p hb.2.1 hp b.third (s.third q) hb.2.2.2 fv hf
      have hforce : boxContains fv.1.1 (s.force q p) := hs.1
      have hvel : boxContains fv.1.2 (s.velocity q p) := hs.2.1
      have hlog : Contains fv.2.real (s.metricOps.logDet q) := hs.2.2
      refine ⟨hforce,hvel,hlog,?_⟩
      have hhalf : Contains (RatInterval.point (1/2)).real ((1:ℝ)/2) := by
        norm_num [RatInterval.point,RatInterval.real,Contains]
      have hkin := vector_dot_sound bits _ _ _ _ hp hvel
      have hres := rat_add_sound _ _ _ _ (rat_add_sound _ _ _ _ (rat_neg_sound _ _ hb.1)
        (rat_mul_sound _ _ _ _ hlog hhalf)) (rat_mul_sound _ _ _ _ hkin hhalf)
      convert hres using 1
      · simp only [one_div]
      · change -model.logDensity q + s.metricOps.logDet q / 2 +
          (∑ i, p i * s.velocity q p i) / 2 = _
        ring

def rmBoxForce {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ)
    (E : BoxVec d → Option (RMDerivativeBox d)) (guess : BoxMat d → RMSpectralGuess d)
    (q p : BoxVec d) : Option (BoxVec d) :=
  (rmPhaseBox bits terms parts fuel alpha E guess q p).map RMPhaseBox.force

def rmBoxVelocity {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ)
    (E : BoxVec d → Option (RMDerivativeBox d)) (guess : BoxMat d → RMSpectralGuess d)
    (q p : BoxVec d) : Option (BoxVec d) :=
  (rmPhaseBox bits terms parts fuel alpha E guess q p).map RMPhaseBox.velocity

theorem rm_box_force_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (E : RMBoxEvaluator s) (guess : BoxMat d → RMSpectralGuess d) (bits terms parts fuel : Nat) :
    RootOracle s.force (rmBoxForce bits terms parts fuel s.alpha E.eval guess) := by
  intro a b q p out ha hb ho
  unfold rmBoxForce at ho
  cases h : rmPhaseBox bits terms parts fuel s.alpha E.eval guess a b with
  | none => simp [h] at ho
  | some r =>
    rw [h] at ho
    change some r.force = some out at ho
    rw [← Option.some.inj ho]
    exact (rm_phase_box_sound s E guess bits terms parts fuel a b q p ha hb r h).1

theorem rm_box_velocity_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (E : RMBoxEvaluator s) (guess : BoxMat d → RMSpectralGuess d) (bits terms parts fuel : Nat) :
    RootOracle s.velocity (rmBoxVelocity bits terms parts fuel s.alpha E.eval guess) := by
  intro a b q p out ha hb ho
  unfold rmBoxVelocity at ho
  cases h : rmPhaseBox bits terms parts fuel s.alpha E.eval guess a b with
  | none => simp [h] at ho
  | some r =>
    rw [h] at ho
    change some r.velocity = some out at ho
    rw [← Option.some.inj ho]
    exact (rm_phase_box_sound s E guess bits terms parts fuel a b q p ha hb r h).2.1

/-- Reuse the actual certified local implicit step. Root-plan validity is
still required for the true model's kick and drift maps. -/
def providerLocalStep {d : Nat} (bits terms parts fuel : Nat) (alpha eps : ℚ)
    (E : BoxVec d → Option (RMDerivativeBox d)) (guess : BoxMat d → RMSpectralGuess d)
    (kp : RootPlan d) (dp : BoxVec d → RootPlan d) (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) :=
  certifiedLocalStep bits eps (rmBoxForce bits terms parts fuel alpha E guess)
    (rmBoxVelocity bits terms parts fuel alpha E guess) kp dp a

theorem provider_local_step_sound {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (E : RMBoxEvaluator s) (guess : BoxMat d → RMSpectralGuess d) (bits terms parts fuel : Nat) (eps : ℚ)
    (kp : RootPlan d) (dp : BoxVec d → RootPlan d) (a out : Phase (BoxVec d)) (z : Phase (Vec d))
    (ha : phaseContains a z) (hk : kp.Valid (kickMap s.force (eps : ℝ) z.1 z.2))
    (hd : ∀ r rr, boxContains r rr → (dp r).Valid (driftMap s.velocity (eps : ℝ) z.1 rr))
    (ho : providerLocalStep bits terms parts fuel s.alpha eps E.eval guess kp dp a = some out) :
    ∃ step : LocalStep s.force s.velocity (eps : ℝ) z, phaseContains out step.output :=
  certified_local_step_sound bits eps s.force s.velocity _ _
    (rm_box_force_sound s E guess bits terms parts fuel) (rm_box_velocity_sound s E guess bits terms parts fuel)
    kp dp a out z ha hk hd ho

theorem rm_phase_invalid_alpha {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ)
    (E : BoxVec d → Option (RMDerivativeBox d)) (guess : BoxMat d → RMSpectralGuess d)
    (q p : BoxVec d) (h : alpha ≤ 0) : rmPhaseBox bits terms parts fuel alpha E guess q p = none := by
  simp [rmPhaseBox,h]

theorem rm_phase_provider_failure {d : Nat} (bits terms parts fuel : Nat) (alpha : ℚ)
    (E : BoxVec d → Option (RMDerivativeBox d)) (guess : BoxMat d → RMSpectralGuess d)
    (q p : BoxVec d) (h : E q = none) : rmPhaseBox bits terms parts fuel alpha E guess q p = none := by
  by_cases ha : alpha ≤ 0 <;> simp [rmPhaseBox,ha,h]

end AxiomInfer.Provider

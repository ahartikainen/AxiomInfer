import AxiomInferPreRustReference.Policy
import AxiomInferWarmupReference.Reference
import AxiomInfer.Numerics.ExpInterval

set_option autoImplicit false
namespace AxiomInfer.PreRustReference
open AxiomInfer.Numerics
open Lean

/-- Pinned finite exponential approximation policy. The midpoint is rounded
onto a dyadic grid via a proved outward enclosure before it is read out. -/
structure ExpBudget where
  terms : Nat
  parts : Nat
  bits : Nat
  tolerance : ℚ
  deriving DecidableEq, Repr

def ExpBudget.valid (b : ExpBudget) : Bool :=
  b.terms > 0 && b.terms ≤ 128 && b.parts > 0 && b.parts ≤ 128 && b.bits ≤ 128 && decide (0 < b.tolerance)

def approxExp (b : ExpBudget) (x : ℚ) : Option ℚ :=
  if !b.valid then none else
  match expEnclose x b.terms b.parts with
  | none => none
  | some raw =>
    let a := raw.regrid b.bits
    if 0 < a.lo ∧ a.hi-a.lo ≤ 2*b.tolerance then some ((a.lo+a.hi)/2) else none

theorem approx_exp_sound (b : ExpBudget) (x y : ℚ) (h : approxExp b x = some y) :
    0 < y ∧ |(y : ℝ)-Real.exp (x : ℝ)| ≤ (b.tolerance : ℝ) := by
  simp only [approxExp] at h
  split at h
  · contradiction
  · cases hr : expEnclose x b.terms b.parts with
    | none => simp [hr] at h
    | some raw =>
      simp only [hr] at h
      split at h
      · rename_i hg
        have hs := rat_regrid_sound b.bits raw _ (exp_enclose_sound _ _ _ _ hr)
        have hwidth : ((raw.regrid b.bits).hi : ℝ)-((raw.regrid b.bits).lo : ℝ) ≤ 2*(b.tolerance : ℝ) := by exact_mod_cast hg.2
        cases h
        constructor
        · linarith [hg.1,(raw.regrid b.bits).ordered]
        · change ((raw.regrid b.bits).lo : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ ((raw.regrid b.bits).hi : ℝ) at hs
          push_cast
          exact abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
      · contradiction

/-- Kinetic mass is the current positive diagonal scalar. Momentum is an
externally addressed draw in that mass convention, not a proved source law. -/
def massEnergy (m : ℚ) (s : Phase) : ℚ := (s.q^2+s.p^2/m)/2
def massLeap (h m : ℚ) (s : Phase) : Phase :=
  let p := s.p-h*s.q/2
  let q := s.q+h*p/m
  ⟨q,p-h*q/2⟩

theorem mass_leap_inverse (h m : ℚ) (s : Phase) : massLeap (-h) m (massLeap h m s) = s := by
  rcases s with ⟨q,p⟩
  simp only [massLeap,Phase.mk.injEq,div_eq_mul_inv]
  constructor <;> ring

def massIntegrate (h m : ℚ) (s : Phase) : Nat → Phase
  | 0 => s
  | n+1 => massIntegrate h m (massLeap h m s) n

structure AdaptiveConfig where
  identity : WarmupReference.Identity
  plan : WarmupReference.Plan
  exp : ExpBudget
  leaps : Nat
  deriving DecidableEq, Repr

def AdaptiveConfig.valid (c : AdaptiveConfig) : Bool :=
  c.identity.model == "standard_normal_1d" && c.identity.algorithm == "rational-adaptive-hmc-v1" &&
  c.identity.backend == "rational" && c.identity.parameterOrder == ["q"] && c.plan.dim == 1 &&
  c.plan.valid && c.identity.valid c.plan && c.exp.valid && c.leaps > 0 && c.leaps ≤ 1024

structure AdaptiveState where
  warmup : WarmupReference.State
  production : List ℚ
  accepted : Nat
  deriving DecidableEq, Repr

def AdaptiveState.valid (c : AdaptiveConfig) (s : AdaptiveState) : Bool :=
  s.warmup.valid c.plan && s.production.length == s.warmup.cursor-c.plan.gains.length && s.accepted ≤ s.warmup.cursor

def adaptiveStart (c : AdaptiveConfig) (q : ℚ) : Option AdaptiveState := do
  if !c.valid then none else
  let w ← WarmupReference.start c.identity c.plan [q]
  pure ⟨w,[],0⟩

def AdaptiveConfig.addr (c : AdaptiveConfig) (k purpose : Nat) : Address := ⟨c.identity.run,c.identity.chain,k,purpose,0⟩

structure Diagnostic where
  stepSize : ℚ
  mass : ℚ
  delta : ℚ
  accepted : Bool
  acceptStat : ℚ
  deriving DecidableEq, Repr

def observe (c : AdaptiveConfig) (source : Source) (s : AdaptiveState) : Option (WarmupReference.Observation × Diagnostic) := do
  let q ← s.warmup.position[0]?
  let m ← s.warmup.diagonal[0]?
  if m ≤ 0 then none else
  let h ← approxExp c.exp (WarmupReference.effectiveLog c.plan s.warmup)
  let p ← draw source (c.addr s.warmup.cursor 0) c.identity.precision
  let u ← draw source (c.addr s.warmup.cursor 1) c.identity.precision
  if 0 ≤ u then none else
  let start : Phase := ⟨q,p⟩
  let finish := massIntegrate h m start c.leaps
  let delta := massEnergy m finish-massEnergy m start
  let accepted := decide (u ≤ -delta)
  let a ← if delta ≤ 0 then some 1 else (approxExp c.exp (-delta)).map (min 1)
  pure (⟨c.identity.address s.warmup.cursor,[if accepted then finish.q else q],a⟩,
        ⟨h,m,delta,accepted,a⟩)

def adaptiveCandidate (c : AdaptiveConfig) (s : AdaptiveState) (w : WarmupReference.State)
    (o : WarmupReference.Observation) (d : Diagnostic) : AdaptiveState :=
  ⟨w,if s.warmup.cursor < c.plan.gains.length then s.production else s.production++o.position,
    s.accepted+(if d.accepted then 1 else 0)⟩

/-- Actual HMC transition followed by the previously proved adaptation step.
Any unavailable approximation or addressed draw is an atomic failure. -/
def adaptiveStep (c : AdaptiveConfig) (source : Source) (s : AdaptiveState) : Option (AdaptiveState × Diagnostic) :=
  if !(c.valid && s.valid c) then none else
  match observe c source s with
  | none => none
  | some (o,d) => match WarmupReference.step c.identity c.plan s.warmup (some o) with
    | none => none
    | some w =>
      let out := adaptiveCandidate c s w o d
      if AdaptiveState.valid c out then some (out,d) else none

theorem adaptive_step_valid (c : AdaptiveConfig) (source : Source) (s t : AdaptiveState) (d : Diagnostic)
    (h : adaptiveStep c source s = some (t,d)) : t.valid c = true := by
  simp only [adaptiveStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · cases h; assumption
        · contradiction

theorem adaptive_production_frozen (c : AdaptiveConfig) (source : Source) (s t : AdaptiveState) (d : Diagnostic)
    (hp : c.plan.gains.length ≤ s.warmup.cursor) (h : adaptiveStep c source s = some (t,d)) :
    t.warmup.dual = s.warmup.dual ∧ t.warmup.diagonal = s.warmup.diagonal ∧ t.warmup.moments = s.warmup.moments := by
  simp only [adaptiveStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i o diag ho
      split at h
      · contradiction
      · rename_i w hw
        split at h
        · cases h
          exact WarmupReference.step_production_frozen c.identity c.plan s.warmup (some o) w hp hw
        · contradiction

theorem adaptive_warmup_no_samples (c : AdaptiveConfig) (source : Source) (s t : AdaptiveState) (d : Diagnostic)
    (hp : s.warmup.cursor < c.plan.gains.length) (h : adaptiveStep c source s = some (t,d)) : t.production = s.production := by
  simp only [adaptiveStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · cases h; simp [adaptiveCandidate,hp]
        · contradiction

def adaptiveRun (c : AdaptiveConfig) (source : Source) (s : AdaptiveState) : Nat → Option AdaptiveState
  | 0 => if c.valid && s.valid c then some s else none
  | n+1 => (adaptiveStep c source s).bind (fun t => adaptiveRun c source t.1 n)

end AxiomInfer.PreRustReference

import AxiomInfer.MCMC.HMC.IntervalTrajectory
import AxiomInfer.MCMC.RMHMC.AcceptanceResolution

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

/-- The model energy oracle is partial. An unavailable energy must never
be replaced by a default interval, nor counted as a rejection. A certified
exclusion requires no energy evaluation. -/
def partialGuardedFinish {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (a : Phase (BoxVec d)) (u : RatInterval)
    (probe : Option (Option (Phase (BoxVec d)))) : Option (Phase (BoxVec d)) :=
  match probe with
  | none => none
  | some none => some a
  | some (some candidate) => do
    let ea ← E a
    let eb ← E candidate
    match ratLogDecision u ea eb with
    | .accept => some candidate
    | .reject => some a
    | .ambiguous => none

def PartialEnergyOracle {d : Nat} (H : Phase (RealVec d) → ℝ)
    (E : Phase (BoxVec d) → Option RatInterval) : Prop :=
  ∀ a z r, phaseContains a z → E a = some r → Contains r.real (H z)

/-- Successful arithmetic refines the exact MH branch, even for an
energy oracle that fails on some input boxes. -/
theorem partial_guarded_finish_sound {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (H : Phase (RealVec d) → ℝ) (hE : PartialEnergyOracle H E)
    (a candidate out : Phase (BoxVec d)) (z y : Phase (RealVec d))
    (u : RatInterval) (r : ℝ) (ha : phaseContains a z) (hb : phaseContains candidate y)
    (hu : Contains u.real r) (ho : partialGuardedFinish E a u (some (some candidate)) = some out) :
    phaseContains out (if r ≤ min 0 (H z - H y) then y else z) := by
  cases ea : E a with
  | none => simp [partialGuardedFinish,ea] at ho
  | some aa =>
    cases eb : E candidate with
    | none => simp [partialGuardedFinish,ea,eb] at ho
    | some bb =>
      have hA := hE a z aa ha ea
      have hB := hE candidate y bb hb eb
      cases hd : ratLogDecision u aa bb with
      | accept =>
        have hp := rat_log_accept_sound _ _ _ _ _ _ hu hA hB hd
        have he : candidate = out := by simpa [partialGuardedFinish,ea,eb,hd] using ho
        rw [← he,if_pos hp]
        exact hb
      | reject =>
        have hp := rat_log_reject_sound _ _ _ _ _ _ hu hA hB hd
        have he : a = out := by simpa [partialGuardedFinish,ea,eb,hd] using ho
        rw [← he,if_neg (not_le_of_gt hp)]
        exact ha
      | ambiguous => simp [partialGuardedFinish,ea,eb,hd] at ho

theorem partial_guarded_finish_excluded {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (a : Phase (BoxVec d)) (u : RatInterval) :
    partialGuardedFinish E a u (some none) = some a := rfl

theorem partial_guarded_finish_missing_energy {d : Nat} (E : Phase (BoxVec d) → Option RatInterval)
    (a candidate : Phase (BoxVec d)) (u : RatInterval)
    (h : E a = none ∨ E candidate = none) :
    partialGuardedFinish E a u (some (some candidate)) = none := by
  rcases h with ha | hb
  · simp [partialGuardedFinish,ha]
  · cases ha : E a <;> simp [partialGuardedFinish,ha,hb]

/-- Conditional finite-budget progress with partial energy evaluation:
the exact probe must eventually stabilize and both energy calls must
return tightening enclosures. -/
theorem partial_guarded_admitted_eventually {d : Nat}
    (E : Nat → Phase (BoxVec d) → Option RatInterval)
    (a candidate : Nat → Phase (BoxVec d)) (u A B : Nat → RatInterval)
    (probe : Nat → Option (Option (Phase (BoxVec d)))) (x y z : ℝ)
    (hprobe : ∀ᶠ p in atTop, probe p = some (some (candidate p)))
    (hA : ∀ᶠ p in atTop, E p (a p) = some (A p))
    (hB : ∀ᶠ p in atTop, E p (candidate p) = some (B p))
    (hu : TighteningScalar u x) (ha : TighteningScalar A y) (hb : TighteningScalar B z)
    (hne : x ≠ min 0 (y-z)) :
    ∀ᶠ p in atTop, (partialGuardedFinish (E p) (a p) (u p) (probe p)).isSome = true := by
  filter_upwards [hprobe,hA,hB,rat_log_decision_eventually _ _ _ _ _ _ hu ha hb hne] with p hp hpa hpb hd
  cases h : ratLogDecision (u p) (A p) (B p) <;> simp [partialGuardedFinish,hp,hpa,hpb,h] at hd ⊢

end AxiomInfer.RMHMC

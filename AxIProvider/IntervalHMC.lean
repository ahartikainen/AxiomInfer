import AxIProvider.Contracts
import AxiomInfer.MCMC.HMC.IntervalTrajectory

set_option autoImplicit false

namespace AxiomInfer.Provider

open AxiomInfer.Numerics AxiomInfer.HMC

/-- Executable partial box evaluations must enclose *all* real inputs in the
box, not only its center. No totality or native AxA implementation is assumed. -/
structure BoxEvaluator {d : Nat} (f : Vec d → Vec d) where
  eval : BoxVec d → Option (BoxVec d)
  sound : ∀ a x b, boxContains a x → eval a = some b → boxContains b (f x)

/-- Convert an existing total certified reference oracle to the partial API. -/
def BoxEvaluator.ofTotal {d : Nat} {f : Vec d → Vec d} (G : BoxVec d → BoxVec d)
    (hG : BoxOracle f G) : BoxEvaluator f where
  eval a := some (G a)
  sound a x b ha hb := by
    rw [← Option.some.inj hb]
    exact hG a x ha

/-- Real half-kick scaling applied to certified rational gradient boxes. -/
def halfKickEvaluator {d : Nat} {f : Vec d → Vec d} (eps : ℚ)
    (G : BoxEvaluator f) : BoxEvaluator (halfKick (eps : ℝ) f) where
  eval a := (G.eval a).map (boxScale (fun _ => eps / 2))
  sound a x b ha hb := by
    cases hg : G.eval a with
    | none => simp [hg] at hb
    | some g =>
      rw [hg] at hb
      change some (boxScale (fun _ => eps / 2) g) = some b at hb
      rw [← Option.some.inj hb]
      have h := box_scale_sound (fun (_ : Fin d) => eps / 2) g (f x) (G.sound a x g ha hg)
      intro i
      simpa [halfKick] using h i

def partialKick {d : Nat} (p : Nat) (G : BoxVec d → Option (BoxVec d))
    (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) :=
  (G a.1).map (fun b => (a.1, boxAdd p a.2 b))

def partialDrift {d : Nat} (p : Nat) (V : BoxVec d → Option (BoxVec d))
    (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) :=
  (V a.2).map (fun b => (boxAdd p a.1 b, a.2))

theorem partial_kick_sound {d : Nat} {g : Vec d → Vec d} (p : Nat) (G : BoxEvaluator g)
    (a b : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (hb : partialKick p G.eval a = some b) : phaseContains b (kick g z) := by
  unfold partialKick at hb
  cases hg : G.eval a.1 with
  | none => simp [hg] at hb
  | some box =>
    rw [hg] at hb
    change some (a.1, boxAdd p a.2 box) = some b at hb
    rw [← Option.some.inj hb]
    exact ⟨ha.1, box_add_sound p _ _ _ _ ha.2 (G.sound _ _ _ ha.1 hg)⟩

theorem partial_drift_sound {d : Nat} {v : Vec d → Vec d} (p : Nat) (V : BoxEvaluator v)
    (a b : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (hb : partialDrift p V.eval a = some b) : phaseContains b (drift v z) := by
  unfold partialDrift at hb
  cases hv : V.eval a.2 with
  | none => simp [hv] at hb
  | some box =>
    rw [hv] at hb
    change some (boxAdd p a.1 box, a.2) = some b at hb
    rw [← Option.some.inj hb]
    exact ⟨box_add_sound p _ _ _ _ ha.1 (V.sound _ _ _ ha.2 hv), ha.2⟩

def partialLeapfrog {d : Nat} (p : Nat) (G V : BoxVec d → Option (BoxVec d))
    (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) := do
  let b ← partialKick p G a
  let c ← partialDrift p V b
  partialKick p G c

theorem partial_leapfrog_sound {d : Nat} {g v : Vec d → Vec d} (p : Nat)
    (G : BoxEvaluator g) (V : BoxEvaluator v) (a b : Phase (BoxVec d)) (z : Phase (Vec d))
    (ha : phaseContains a z) (hb : partialLeapfrog p G.eval V.eval a = some b) :
    phaseContains b (leapfrog g v z) := by
  unfold partialLeapfrog at hb
  cases hk : partialKick p G.eval a with
  | none => simp [hk] at hb
  | some c =>
    rw [hk] at hb
    change (partialDrift p V.eval c).bind (partialKick p G.eval) = some b at hb
    cases hd : partialDrift p V.eval c with
    | none => simp [hd] at hb
    | some e =>
      rw [hd] at hb
      change partialKick p G.eval e = some b at hb
      exact partial_kick_sound p G _ _ _
        (partial_drift_sound p V _ _ _ (partial_kick_sound p G _ _ _ ha hk) hd) hb

def partialIntegrate {d : Nat} (p : Nat) (G V : BoxVec d → Option (BoxVec d)) :
    Nat → Phase (BoxVec d) → Option (Phase (BoxVec d))
  | 0, a => some a
  | n+1, a => (partialIntegrate p G V n a).bind (partialLeapfrog p G V)

theorem partial_integrate_sound {d : Nat} {g v : Vec d → Vec d} (p : Nat)
    (G : BoxEvaluator g) (V : BoxEvaluator v) (n : Nat) (a b : Phase (BoxVec d)) (z : Phase (Vec d))
    (ha : phaseContains a z) (hb : partialIntegrate p G.eval V.eval n a = some b) :
    phaseContains b (integrate g v n z) := by
  induction n generalizing b with
  | zero =>
    change some a = some b at hb
    rw [← Option.some.inj hb]
    exact ha
  | succ n ih =>
    rw [partialIntegrate] at hb
    cases hc : partialIntegrate p G.eval V.eval n a with
    | none => simp [hc] at hb
    | some c =>
      rw [hc] at hb
      change partialLeapfrog p G.eval V.eval c = some b at hb
      exact partial_leapfrog_sound p G V c b _ (ih c hc) hb

theorem partial_integrate_failure_sticky {d : Nat} (p n : Nat) (G V : BoxVec d → Option (BoxVec d))
    (a : Phase (BoxVec d)) (h : partialIntegrate p G V n a = none) :
    partialIntegrate p G V (n+1) a = none := by
  rw [partialIntegrate, h]
  rfl

theorem partial_leapfrog_first_failure {d : Nat} (p : Nat) (G V : BoxVec d → Option (BoxVec d))
    (a : Phase (BoxVec d)) (h : G a.1 = none) : partialLeapfrog p G V a = none := by
  simp [partialLeapfrog, partialKick, h]

/-- A model-bound derivative provider supplies the gradient to the actual
rational interval trajectory. A successful result encloses the ideal trajectory;
a failed or unsupported evaluation returns none, never a false acceptance. -/
def providerIntegrate {d : Nat} {model : Model d} (b : BoundProvider model) (eps : ℚ)
    (G : BoxEvaluator b.oracle.eval) {v : Vec d → Vec d} (V : BoxEvaluator v)
    (p n : Nat) (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) :=
  partialIntegrate p (halfKickEvaluator eps G).eval V.eval n a

theorem provider_integrate_sound {d : Nat} {model : Model d} (b : BoundProvider model) (eps : ℚ)
    (G : BoxEvaluator b.oracle.eval) {v : Vec d → Vec d} (V : BoxEvaluator v)
    (p n : Nat) (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (hout : providerIntegrate b eps G V p n a = some out) :
    phaseContains out (integrate (halfKick (eps : ℝ) b.oracle.eval) v n z) :=
  partial_integrate_sound p (halfKickEvaluator eps G) V n a out z ha hout

end AxiomInfer.Provider

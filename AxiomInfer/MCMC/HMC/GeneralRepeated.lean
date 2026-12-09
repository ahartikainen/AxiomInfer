import AxiomInfer.MCMC.HMC.RepeatedTransition
import AxiomInfer.MCMC.HMC.IntervalTransition

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AxiomInfer.HMC

open AxiomInfer.Numerics

/-- General finite path refinement without any assumption of a quadratic
potential. This uses the same ideal random draws and retains enclosures. -/
def boxLogPosition {d : Nat} (p n : Nat) (G V : BoxVec d → BoxVec d)
    (H : Phase (BoxVec d) → RatInterval) (q : BoxVec d) (r : BoxDraw d) : Option (BoxVec d) :=
  (boxTransition p n G V H (q,r.momentum) r.uniform).map Prod.fst

noncomputable def idealLogPosition {d : Nat} (n : Nat) (g v : RealVec d → RealVec d)
    (h : Phase (RealVec d) → ℝ) (q : RealVec d) (r : IdealDraw d) : RealVec d :=
  (referenceTransition g v h n (q,r.momentum) r.uniform).1

theorem box_log_position_sound {d : Nat} (p n : Nat) (g v : RealVec d → RealVec d)
    (h : Phase (RealVec d) → ℝ) (G V : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (hh : EnergyOracle h H)
    (q out : BoxVec d) (x : RealVec d) (b : BoxDraw d) (r : IdealDraw d)
    (hq : boxContains q x) (hr : DrawContains b r)
    (hs : boxLogPosition p n G V H q b = some out) :
    boxContains out (idealLogPosition n g v h x r) := by
  unfold boxLogPosition at hs
  cases ht : boxTransition p n G V H (q,b.momentum) b.uniform with
  | none => simp [ht] at hs
  | some z =>
    simp [ht] at hs
    rw [← hs]
    have hinput : phaseContains (q,b.momentum) (x,r.momentum) := ⟨hq,hr.1⟩
    have hphase : phaseContains z (referenceTransition g v h n (x,r.momentum) r.uniform) :=
      box_transition_sound p n g v h G V H hg hv hh (q,b.momentum) z (x,r.momentum) b.uniform r.uniform hinput hr.2 ht
    exact hphase.1

def boxLogRun {d : Nat} (p n : Nat) (G V : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval) :
    List (BoxDraw d) → BoxVec d → Option (BoxVec d)
  | [], q => some q
  | b::bs, q => (boxLogPosition p n G V H q b).bind (boxLogRun p n G V H bs)

noncomputable def idealLogRun {d : Nat} (n : Nat) (g v : RealVec d → RealVec d) (h : Phase (RealVec d) → ℝ) :
    List (IdealDraw d) → RealVec d → RealVec d
  | [], q => q
  | r::rs, q => idealLogRun n g v h rs (idealLogPosition n g v h q r)

theorem box_log_run_sound {d : Nat} (p n : Nat) (g v : RealVec d → RealVec d) (h : Phase (RealVec d) → ℝ)
    (G V : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (hh : EnergyOracle h H)
    (bs : List (BoxDraw d)) (rs : List (IdealDraw d)) (q out : BoxVec d) (x : RealVec d)
    (hq : boxContains q x) (hr : List.Forall₂ DrawContains bs rs)
    (hs : boxLogRun p n G V H bs q = some out) : boxContains out (idealLogRun n g v h rs x) := by
  induction hr generalizing q x out with
  | nil =>
    simp [boxLogRun] at hs
    subst out
    exact hq
  | cons hbr hrest ih =>
    rw [boxLogRun] at hs
    rename_i b r bs rs
    cases ht : boxLogPosition p n G V H q b with
    | none => simp [ht] at hs
    | some next =>
      have hn : boxLogRun p n G V H bs next = some out := by simpa [ht] using hs
      exact ih next out (idealLogPosition n g v h x r) (box_log_position_sound p n g v h G V H hg hv hh q next x b r hq hbr ht) hn

/-- Coordinatewise error for the final readout of an arbitrary finite
successful path. No rounded midpoint is used as the next state. -/
theorem general_run_readout_error {d : Nat} (p n : Nat) (g v : RealVec d → RealVec d) (h : Phase (RealVec d) → ℝ)
    (G V : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval)
    (hg : BoxOracle g G) (hv : BoxOracle v V) (hh : EnergyOracle h H)
    (bs : List (BoxDraw d)) (rs : List (IdealDraw d)) (q : BoxVec d) (x : RealVec d)
    (hq : boxContains q x) (hr : List.Forall₂ DrawContains bs rs) (tol : ℚ) (out : Fin d → ℚ)
    (hs : (boxLogRun p n G V H bs q).bind (fun a => positionReadout a tol) = some out) :
    ∀ i, |(out i : ℝ)-(idealLogRun n g v h rs x) i| ≤ (tol : ℝ) := by
  cases ht : boxLogRun p n G V H bs q with
  | none => simp [ht] at hs
  | some a =>
    exact position_readout_sound a _ tol out (box_log_run_sound p n g v h G V H hg hv hh bs rs q a x hq hr ht)
      (by simpa [ht] using hs)

end AxiomInfer.HMC

import AxiomInfer.Variational.PathwiseGradient
import AxiomInfer.Numerics.ElementaryInterval
import AxiomInfer.MCMC.HMC.IntervalTrajectory

set_option autoImplicit false
namespace AxiomInfer.Variational

open AxiomInfer.Numerics

abbrev Box (d : Nat) := Fin d → RatInterval

/-- Exponentiate rational log scales. A failed scale evaluation invalidates
this attempt, rather than inventing a variance. -/
def scaleBoxes {d : Nat} (logScale : Fin d → ℚ) (terms parts : Nat) : Option (Box d) :=
  let result := fun i => expEnclose (logScale i) terms parts
  if h : ∀ i, (result i).isSome then some (fun i => (result i).get (h i)) else none

theorem scale_boxes_sound {d : Nat} (logScale : Fin d → ℚ) (terms parts : Nat) (out : Box d)
    (h : scaleBoxes logScale terms parts = some out) :
    ∀ i, Contains (out i).real (Real.exp (logScale i : ℝ)) := by
  unfold scaleBoxes at h
  dsimp only at h
  split at h
  next hs =>
    rw [← Option.some.inj h]
    intro i
    exact exp_enclose_sound _ _ _ _ (Option.some_get (hs i)).symm
  next => contradiction

/-- Pathwise log-scale derivative of the fixed-noise sample. -/
def logScaleGradient {d : Nat} (p : Nat) (g sigma noise : Box d) : Box d :=
  fun i => (((g i).mul (sigma i)).mul (noise i) |>.add (RatInterval.point 1)).regrid p

theorem log_scale_gradient_sound {d : Nat} (p : Nat) (g sigma noise : Box d) (gr s e : Vec d)
    (hg : HMC.boxContains g gr) (hs : HMC.boxContains sigma s) (he : HMC.boxContains noise e) :
    HMC.boxContains (logScaleGradient p g sigma noise) (fun i => gr i*s i*e i+1) := by
  intro i
  exact rat_regrid_sound p _ _ (rat_add_sound _ _ _ _
    (rat_mul_sound _ _ _ _ (rat_mul_sound _ _ _ _ (hg i) (hs i)) (he i)) (rat_point_sound 1))

/-- Complete fixed-noise mean-field gradient evaluation. AxiomAD must
provide a certified model gradient on the full theta enclosure. -/
def meanFieldGradientBox {d : Nat} (p terms parts : Nat) (mu logScale : Fin d → ℚ)
    (noise : Box d) (G : Box d → Box d) : Option (Box d × Box d) := do
  let sigma ← scaleBoxes logScale terms parts
  let theta := boxMeanField p (HMC.boxPoint mu) sigma noise
  let g := G theta
  return (g,logScaleGradient p g sigma noise)

theorem mean_field_gradient_box_sound {d : Nat} (p terms parts : Nat) (mu logScale : Fin d → ℚ)
    (noise : Box d) (G : Box d → Box d) (g : Vec d → Vec d) (e : Vec d)
    (he : HMC.boxContains noise e) (hg : HMC.BoxOracle g G) (out : Box d × Box d)
    (h : meanFieldGradientBox p terms parts mu logScale noise G = some out) :
    let theta := meanFieldTheta (fun i => (mu i : ℝ)) (fun i => (logScale i : ℝ)) e
    HMC.boxContains out.1 (g theta) ∧
      HMC.boxContains out.2 (fun i => g theta i * Real.exp (logScale i : ℝ)*e i+1) := by
  unfold meanFieldGradientBox at h
  cases hs : scaleBoxes logScale terms parts with
  | none => simp [hs] at h
  | some sigma =>
    simp [hs] at h
    rw [← h]
    have hsig := scale_boxes_sound logScale terms parts sigma hs
    have ht := box_mean_field_sound p (HMC.boxPoint mu) sigma noise _ _ e (HMC.box_point_sound mu) hsig he
    have hgrad := hg _ _ ht
    exact ⟨hgrad,log_scale_gradient_sound p _ _ _ _ _ _ hgrad hsig he⟩

/-- Full-rank strict-lower coordinates use g_i * epsilon_j. The diagonal
log-coordinate uses the same formula as mean field; unused entries are
exact zero. -/
def lowerGradientBox {d : Nat} (p : Nat) (g noise : Box d) (i j : Fin d) : RatInterval :=
  if j < i then ((g i).mul (noise j)).regrid p else RatInterval.point 0

theorem lower_gradient_box_sound {d : Nat} (p : Nat) (g noise : Box d) (gr e : Vec d)
    (hg : HMC.boxContains g gr) (he : HMC.boxContains noise e) (i j : Fin d) :
    Contains (lowerGradientBox p g noise i j).real (if j < i then gr i*e j else 0) := by
  unfold lowerGradientBox
  by_cases h : j < i
  · rw [if_pos h, if_pos h]
    exact rat_regrid_sound p _ _ (rat_mul_sound _ _ _ _ (hg i) (he j))
  · rw [if_neg h, if_neg h]
    exact rat_point_sound 0

/-- Weighted arithmetic in a stochastic gradient update can be audited
independently of the randomness and statistical convergence. -/
def ascentBox {d : Nat} (p : Nat) (step : ℚ) (params gradient : Box d) : Box d :=
  fun i => ((params i).add ((RatInterval.point step).mul (gradient i))).regrid p

theorem ascent_box_sound {d : Nat} (p : Nat) (step : ℚ) (params gradient : Box d) (x g : Vec d)
    (hx : HMC.boxContains params x) (hg : HMC.boxContains gradient g) :
    HMC.boxContains (ascentBox p step params gradient) (fun i => x i+(step : ℝ)*g i) := by
  intro i
  exact rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ (hx i)
    (rat_mul_sound _ _ _ _ (rat_point_sound step) (hg i)))

end AxiomInfer.Variational

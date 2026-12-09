import AxiomInfer.Probability.GaussianVector
import AxiomInfer.MCMC.HMC.Gaussian
import AxiomInfer.MCMC.HMC.GeneralRepeated

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AxiomInfer.HMC

open AxiomInfer.Numerics AxiomInfer.Probability
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- All-or-nothing collection in logical coordinate order. The empty
vector succeeds. No missing variate is replaced by a constant. -/
def gatherOptions {A : Type*} {d : Nat} (a : Fin d → Option A) : Option (Fin d → A) :=
  if h : ∀ i, (a i).isSome then some (fun i => (a i).get (h i)) else none

theorem gather_options_some {A : Type*} {d : Nat} (a : Fin d → Option A) (out : Fin d → A) :
    gatherOptions a = some out ↔ ∀ i, a i = some (out i) := by
  constructor
  · intro h
    unfold gatherOptions at h
    split at h
    next hs =>
      rw [← Option.some.inj h]
      exact fun i => (Option.some_get (hs i)).symm
    next => contradiction
  · intro h
    have hs : ∀ i, (a i).isSome := fun i => by simp [h i]
    unfold gatherOptions
    rw [dif_pos hs]
    congr 1
    funext i
    have he := Option.some_get (hs i)
    exact Option.some.inj (he.trans (h i))

theorem gather_options_none {A : Type*} {d : Nat} (a : Fin d → Option A) :
    gatherOptions a = none ↔ ∃ i, a i = none := by
  classical
  unfold gatherOptions
  by_cases h : ∀ i, (a i).isSome
  · rw [dif_pos h]
    constructor
    · intro he; contradiction
    · rintro ⟨i,hi⟩
      have hn := h i
      simp [hi] at hn
  · rw [dif_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    have hn : a i = none := by cases hh : a i <;> simp_all
    exact ⟨fun _ => ⟨i,hn⟩,fun _ => rfl⟩

/-- If all coordinates certify, collecting them preserves the same
coordinatewise reference relation, including genuine exhaustion. -/
theorem gather_options_rel {A B : Type*} {d : Nat} (rel : A → B → Prop)
    (a : Fin d → Option A) (b : Fin d → Option B) (h : ∀ i, Option.Rel rel (a i) (b i)) :
    Option.Rel (fun (x : Fin d → A) (y : Fin d → B) => ∀ i, rel (x i) (y i)) (gatherOptions a) (gatherOptions b) := by
  cases ha : gatherOptions a with
  | none =>
    obtain ⟨i,hi⟩ := (gather_options_none a).mp ha
    have hr := h i
    rw [hi] at hr
    have hbi : b i = none := by cases hbi : b i <;> simp_all
    have hb : gatherOptions b = none := (gather_options_none b).mpr ⟨i,hbi⟩
    rw [hb]
    exact Option.Rel.none
  | some x =>
    have hx := (gather_options_some a x).mp ha
    have hb : ∀ i, (b i).isSome := by
      intro i
      have hr := h i
      rw [hx i] at hr
      cases hbi : b i with
      | none => rw [hbi] at hr; cases hr
      | some v => simp
    let y : Fin d → B := fun i => (b i).get (hb i)
    have hy : ∀ i, b i = some (y i) := fun i => (Option.some_get (hb i)).symm
    rw [(gather_options_some b y).mpr hy]
    apply Option.Rel.some
    intro i
    have hr := h i
    rw [hx i,hy i] at hr
    cases hr with
    | some hr => exact hr

/-- Scalar capped rejection followed by a certified variance scale. An
outer failure means unresolved arithmetic, not random-trial exhaustion. -/
def scaledGaussianBox (terms parts fuel : Nat) (variance : RatInterval)
    (draws : List (GaussianDraw RatInterval)) : Option (Option RatInterval) := do
  match ← gaussianRunBox terms parts fuel draws with
  | none => return none
  | some z => return some (← gaussianScaleBox variance z fuel)

noncomputable def scaledGaussian (variance : ℝ) (draws : List (GaussianDraw ℝ)) : Option ℝ :=
  (gaussianRun draws).map (fun z => Real.sqrt variance*z)

theorem scaled_gaussian_box_sound (terms parts fuel : Nat) (v : RatInterval) (variance : ℝ)
    (hv : Contains v.real variance) (bs : List (GaussianDraw RatInterval)) (rs : List (GaussianDraw ℝ))
    (hr : List.Forall₂ GaussianDrawContains bs rs) (out : Option RatInterval)
    (ho : scaledGaussianBox terms parts fuel v bs = some out) :
    Option.Rel (fun a x => Contains a.real x) out (scaledGaussian variance rs) := by
  unfold scaledGaussianBox at ho
  cases ht : gaussianRunBox terms parts fuel bs with
  | none => simp [ht] at ho
  | some result =>
    have hs := gaussian_run_box_sound terms parts fuel bs rs hr result ht
    cases hR : gaussianRun rs with
    | none =>
      rw [hR] at hs
      cases hs
      simp [ht] at ho
      subst out
      rw [scaledGaussian,hR]
      exact Option.Rel.none
    | some x =>
      rw [hR] at hs
      cases hs with
      | some h =>
        rename_i a
        cases hb : gaussianScaleBox v a fuel with
        | none => simp [ht,hb] at ho
        | some o =>
          simp [ht,hb] at ho
          subst out
          rw [scaledGaussian,hR]
          exact Option.Rel.some (gaussian_scale_box_sound v a variance x fuel hv h o hb)

/-- Whole momentum vector: every coordinate receives its own supplied
logical retry stream. No numerical failure is converted to an exhausted
Gaussian trial; the outer option is preserved. -/
def momentumBox {d : Nat} (terms parts fuel : Nat) (variance : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) : Option (Option (BoxVec d)) :=
  (gatherOptions (fun i => scaledGaussianBox terms parts fuel (variance i) (draws i))).map gatherOptions

noncomputable def generatedMomentum {d : Nat} (variance : RealVec d)
    (draws : Fin d → List (GaussianDraw ℝ)) : Option (RealVec d) :=
  gatherOptions (fun i => scaledGaussian (variance i) (draws i))

theorem momentum_box_sound {d : Nat} (terms parts fuel : Nat) (variance : BoxVec d) (v : RealVec d)
    (hv : boxContains variance v) (bs : Fin d → List (GaussianDraw RatInterval))
    (rs : Fin d → List (GaussianDraw ℝ)) (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i))
    (out : Option (BoxVec d)) (h : momentumBox terms parts fuel variance bs = some out) :
    Option.Rel boxContains out (generatedMomentum v rs) := by
  unfold momentumBox at h
  cases hg : gatherOptions (fun i => scaledGaussianBox terms parts fuel (variance i) (bs i)) with
  | none => simp [hg] at h
  | some values =>
    simp [hg] at h
    rw [← h]
    exact gather_options_rel (fun a x => Contains a.real x) values _ (fun i =>
      scaled_gaussian_box_sound terms parts fuel (variance i) (v i) (hv i) (bs i) (rs i) (hr i)
        (values i) ((gather_options_some _ values).mp hg i))

/-- The mathematical scale law is precisely the momentum law already used
in the invariant diagonal-mass HMC kernel. -/
theorem generated_momentum_law {d : Nat} (m : DiagonalMass d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (scaleGaussian m.variance) =
      momentumLaw (diagonalVelocity m) (diagonalNormalizer m) := by
  rw [joint_gaussian_scale_law,diagonal_momentum_product]

/-- Exact reference: capped Gaussian exhaustion is a self-loop. The
budget and random streams must be state-independent for this fallback
to preserve invariance. A numerical failure is NOT a self-loop. -/
noncomputable def generatedPosition {d : Nat} (n : Nat) (g v : RealVec d → RealVec d)
    (h : Phase (RealVec d) → ℝ) (q variance : RealVec d) (draws : Fin d → List (GaussianDraw ℝ))
    (u : ℝ) : RealVec d :=
  match generatedMomentum variance draws with
  | none => q
  | some m => (referenceTransition g v h n (q,m) (Real.log u)).1

/-- Executable end-to-end fixed-length HMC enclosure, including the capped
Gaussian refresh and the log transform of the original acceptance draw. -/
def generatedPositionBox {d : Nat} (p n terms parts fuel : Nat) (G V : BoxVec d → BoxVec d)
    (H : Phase (BoxVec d) → RatInterval) (q variance : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) (u : RatInterval) : Option (BoxVec d) := do
  match ← momentumBox terms parts fuel variance draws with
  | none => return q
  | some m =>
    let logU ← logInterval u terms parts fuel
    return (← boxTransition p n G V H (q,m) logU).1

theorem generated_position_box_sound {d : Nat} (p n terms parts fuel : Nat)
    (g v : RealVec d → RealVec d) (h : Phase (RealVec d) → ℝ) (G V : BoxVec d → BoxVec d)
    (H : Phase (BoxVec d) → RatInterval) (hg : BoxOracle g G) (hv : BoxOracle v V) (hh : EnergyOracle h H)
    (q variance out : BoxVec d) (x var : RealVec d) (hq : boxContains q x) (hvar : boxContains variance var)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i)) (u : RatInterval) (ur : ℝ)
    (hu : Contains u.real ur) (ho : generatedPositionBox p n terms parts fuel G V H q variance bs u = some out) :
    boxContains out (generatedPosition n g v h x var rs ur) := by
  unfold generatedPositionBox at ho
  cases hm : momentumBox terms parts fuel variance bs with
  | none => simp [hm] at ho
  | some result =>
    have he := momentum_box_sound terms parts fuel variance var hvar bs rs hr result hm
    cases hR : generatedMomentum var rs with
    | none =>
      rw [hR] at he
      cases he
      simp [hm] at ho
      subst out
      rw [generatedPosition,hR]
      exact hq
    | some m =>
      rw [hR] at he
      cases he with
      | some hmomentum =>
        rename_i b
        cases hl : logInterval u terms parts fuel with
        | none => simp [hm,hl] at ho
        | some l =>
          cases ht : boxTransition p n G V H (q,b) l with
          | none => simp [hm,hl,ht] at ho
          | some z =>
            simp [hm,hl,ht] at ho
            rw [← ho,generatedPosition,hR]
            exact (box_transition_sound p n g v h G V H hg hv hh (q,b) z (x,m) l (Real.log ur)
              ⟨hq,hmomentum⟩ (log_interval_sound _ _ _ _ _ _ hu hl) ht).1

end AxiomInfer.HMC

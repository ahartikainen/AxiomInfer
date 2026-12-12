import AxiomInferPositionProvider.Search
import AxiomInfer.MCMC.RMHMC.PartialGuardFinish

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics Filter MeasureTheory Set
open scoped Topology

/-- An exclusion fallback is evaluated only if the primary certificate
is unresolved. Neither an unproved exclusion nor a failed solve is a hold. -/
def completionProbe {A : Type*} (primary : Option (Option A)) (excluded : Unit → Bool) : Option (Option A) :=
  match primary with
  | some a => some a
  | none => if excluded () then some none else none

theorem completion_probe_sound {A : Type*} (primary : Option (Option A))
    (excluded : Unit → Bool) (P : Option A → Prop)
    (hp : ∀ a, primary = some a → P a) (he : excluded () = true → P none)
    (a : Option A) (ho : completionProbe primary excluded = some a) : P a := by
  cases h : primary with
  | none =>
    by_cases hx : excluded () = true
    · have ha : none = a := by simpa [completionProbe,h,hx] using ho
      subst a
      exact he hx
    · simp [completionProbe,h,hx] at ho
  | some v =>
    have ha : v = a := by simpa [completionProbe,h] using ho
    subst a
    exact hp v h

theorem completion_probe_excluded {A : Type*} (primary : Option (Option A))
    (excluded : Unit → Bool) (h : primary = none) (he : excluded () = true) :
    completionProbe primary excluded = some none := by simp [completionProbe,h,he]

theorem completion_probe_unresolved {A : Type*} (primary : Option (Option A))
    (excluded : Unit → Bool) (h : primary = none) (he : excluded () = false) :
    completionProbe primary excluded = none := by simp [completionProbe,h,he]

/-- Increasing the finite budget cannot replace an already resolved
attempt or its recorded precision. This is not a claim that the first
resolved enclosure has arbitrarily small width. -/
theorem position_precision_search_append_stable {A : Type*} (attempt : Nat → Option A)
    (ps more : List Nat) (out : Nat × A) (h : positionPrecisionSearch attempt ps = some out) :
    positionPrecisionSearch attempt (ps ++ more) = some out := by
  induction ps with
  | nil => simp [positionPrecisionSearch] at h
  | cons p ps ih =>
    cases hp : attempt p with
    | none =>
      have ht : positionPrecisionSearch attempt ps = some out := by simpa [positionPrecisionSearch,hp] using h
      simpa [positionPrecisionSearch,hp] using ih ht
    | some a => simpa [positionPrecisionSearch,hp] using h

/-- The non-random proposal and energy evaluations eventually provide
either a genuine exclusion or a certified candidate and tightening
energy endpoints. Excluded proposals need no energy evaluations. -/
def PartialFinishProgress {d : Nat} (E : Nat → Phase (BoxVec d) → Option RatInterval)
    (a : Nat → Phase (BoxVec d)) (probe : Nat → Option (Option (Phase (BoxVec d)))) : Prop :=
  (∀ᶠ p in atTop, probe p = some none) ∨
    ∃ (candidate : Nat → Phase (BoxVec d)) (A B : Nat → RatInterval) (y z : ℝ),
      (∀ᶠ p in atTop, probe p = some (some (candidate p))) ∧
      (∀ᶠ p in atTop, E p (a p) = some (A p)) ∧
      (∀ᶠ p in atTop, E p (candidate p) = some (B p)) ∧
      TighteningScalar A y ∧ TighteningScalar B z

/-- Conditional almost-sure completion of the actual partial energy
finish, for a fixed proposal, under the continuous acceptance source.
The old and new exact energies cannot depend on the acceptance draw. -/
theorem completion_partial_finish_ae {d : Nat} (E : Nat → Phase (BoxVec d) → Option RatInterval)
    (a : Nat → Phase (BoxVec d)) (probe : Nat → Option (Option (Phase (BoxVec d))))
    (u : ℝ → Nat → RatInterval) (hp : PartialFinishProgress E a probe)
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r)) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      ∀ᶠ p in atTop, (partialGuardedFinish (E p) (a p) (u r p) (probe p)).isSome = true := by
  rcases hp with hx | ⟨candidate,A,B,y,z,hprobe,hA,hB,ha,hb⟩
  · apply Filter.Eventually.of_forall
    intro r
    filter_upwards [hx] with p h
    simp [partialGuardedFinish,h]
  · filter_upwards [hu,log_uniform_no_tie (min 0 (y-z))] with r hr hne
    exact partial_guarded_admitted_eventually E a candidate (u r) A B probe (Real.log r) y z hprobe hA hB hr ha hb hne

/-- Project a resolved phase transition. Inner none represents certified
Gaussian exhaustion; outer none remains a numerical failure. -/
def completionPositionFinish {d : Nat} (q : BoxVec d) (refresh : Option (Option (BoxVec d)))
    (transition : BoxVec d → Option (Phase (BoxVec d))) : Option (BoxVec d) :=
  match refresh with
  | none => none
  | some none => some q
  | some (some p) => (transition p).map Prod.fst

theorem completion_position_finish_exhausted {d : Nat} (q : BoxVec d)
    (transition : BoxVec d → Option (Phase (BoxVec d))) :
    completionPositionFinish q (some none) transition = some q := rfl

theorem completion_position_finish_unresolved {d : Nat} (q : BoxVec d)
    (transition : BoxVec d → Option (Phase (BoxVec d))) :
    completionPositionFinish q none transition = none := rfl

/-- Compose a finite successful refresh and a partial phase finish.
These are per-tape progress hypotheses, not a proof of convergence of
the model's spectral, Gaussian, or implicit-root oracles. -/
theorem completion_position_finite_ae {d : Nat} (q : Nat → BoxVec d)
    (refresh : Nat → Option (Option (BoxVec d)))
    (transition : Nat → BoxVec d → ℝ → Option (Phase (BoxVec d)))
    (h : (∀ᶠ p in atTop, refresh p = some none) ∨
      ∃ mom : Nat → BoxVec d, (∀ᶠ p in atTop, refresh p = some (some (mom p))) ∧
        (∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
          ∀ᶠ p in atTop, (transition p (mom p) r).isSome = true)) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∃ k p out,
      positionPrecisionSearch (fun j => completionPositionFinish (q j) (refresh j)
        (fun m => transition j m r)) (List.range (k+1)) = some (p,out) := by
  apply position_precision_search_ae
  rcases h with hx | ⟨mom,hm,ht⟩
  · apply Filter.Eventually.of_forall
    intro r
    obtain ⟨p,hp⟩ := hx.exists
    exact ⟨p,q p,by simp [completionPositionFinish,hp]⟩
  · filter_upwards [ht] with r hr
    obtain ⟨p,hp,hv⟩ := (hm.and hr).exists
    cases hs : transition p (mom p) r with
    | none => simp [hs] at hv
    | some out => exact ⟨p,out.1,by simp [completionPositionFinish,hp,hs]⟩

end AxiomInfer.Provider

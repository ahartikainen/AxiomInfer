import Mathlib.MeasureTheory.Measure.Basic

set_option autoImplicit false
namespace AxiomInfer.Provider
open Filter MeasureTheory

/-- A finite sequence of arithmetic attempts. The caller must bind every
attempt to the same mathematical input, policy, and random tape. No random
source is sampled inside the search and exhaustion returns none. -/
def positionPrecisionSearch {A : Type*} (attempt : Nat → Option A) : List Nat → Option (Nat × A)
  | [] => none
  | p :: ps => match attempt p with
    | some a => some (p,a)
    | none => positionPrecisionSearch attempt ps

theorem position_precision_search_selected {A : Type*} (attempt : Nat → Option A)
    (ps : List Nat) (p : Nat) (a : A) (h : positionPrecisionSearch attempt ps = some (p,a)) :
    p ∈ ps ∧ attempt p = some a := by
  induction ps with
  | nil => simp [positionPrecisionSearch] at h
  | cons k ks ih =>
    cases hk : attempt k with
    | none =>
      obtain ⟨hm,he⟩ := ih (by simpa [positionPrecisionSearch,hk] using h)
      exact ⟨List.mem_cons_of_mem _ hm,he⟩
    | some v =>
      have he : k = p ∧ v = a := by simpa [positionPrecisionSearch,hk] using h
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨List.mem_cons_self,hk⟩

theorem position_precision_search_none {A : Type*} (attempt : Nat → Option A) (ps : List Nat) :
    positionPrecisionSearch attempt ps = none ↔ ∀ p ∈ ps, attempt p = none := by
  induction ps with
  | nil => simp [positionPrecisionSearch]
  | cons p ps ih => cases h : attempt p <;> simp [positionPrecisionSearch,h,ih]

/-- Successful resolution at any precision gives a finite successful
prefix. This is conditional progress, not a uniform complexity bound. -/
theorem position_precision_search_finite {A : Type*} (attempt : Nat → Option A)
    (h : ∃ p a, attempt p = some a) :
    ∃ k p a, positionPrecisionSearch attempt (List.range (k+1)) = some (p,a) := by
  obtain ⟨k,v,hv⟩ := h
  cases hs : positionPrecisionSearch attempt (List.range (k+1)) with
  | none =>
    have he := (position_precision_search_none attempt _).mp hs k (List.mem_range.mpr (Nat.lt_succ_self _))
    rw [hv] at he
    contradiction
  | some out => exact ⟨k,out.1,out.2,hs⟩

theorem position_precision_search_sound {A : Type*} (attempt : Nat → Option A) (P : A → Prop)
    (hs : ∀ p a, attempt p = some a → P a) (ps : List Nat) (p : Nat) (a : A)
    (ho : positionPrecisionSearch attempt ps = some (p,a)) : P a :=
  hs p a (position_precision_search_selected attempt ps p a ho).2

/-- Almost-sure finite resolution follows from an almost-sure successful
precision, without converting any unresolved attempt into a sample. -/
theorem position_precision_search_ae {S A : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (attempt : S → Nat → Option A)
    (h : ∀ᵐ r ∂μ, ∃ p a, attempt r p = some a) :
    ∀ᵐ r ∂μ, ∃ k p a, positionPrecisionSearch (attempt r) (List.range (k+1)) = some (p,a) := by
  filter_upwards [h] with r hr
  exact position_precision_search_finite (attempt r) hr

end AxiomInfer.Provider

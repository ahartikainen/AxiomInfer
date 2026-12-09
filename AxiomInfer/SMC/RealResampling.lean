import AxiomInfer.Probability.RealCategorical
import AxiomInfer.SMC.NumericalResampling

set_option autoImplicit false
namespace AxiomInfer.SMC

open AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory

/-- Resample from unquantized real potentials. Input enclosures and the
original uniforms remain fixed for one refinement attempt. -/
def boxRealResample (p n : Nat) (w : Nat → RatInterval) (us : List RatInterval) : List (Option Nat) :=
  us.map (boxRealSelect p w n)

noncomputable def idealRealResample (n : Nat) (w : Nat → ℝ) (us : List ℝ) : List (Option Nat) :=
  us.map (fun u => realSelect w n (u*realPrefix w n))

def AncestorRefines (a b : Option Nat) : Prop := ∀ j, a = some j → b = some j

theorem box_real_resample_sound (p n : Nat) (b : Nat → RatInterval) (w : Nat → ℝ)
    (hb : ∀ i, Contains (b i).real (w i)) (hw : ∀ i, 0 ≤ w i)
    (us : List RatInterval) (rs : List ℝ) (hu : List.Forall₂ (fun a r => Contains a.real r) us rs) :
    List.Forall₂ AncestorRefines (boxRealResample p n b us) (idealRealResample n w rs) := by
  induction hu with
  | nil => exact List.Forall₂.nil
  | cons h ht ih =>
    apply List.Forall₂.cons _ ih
    intro j hj
    exact box_real_select_sound p b w hb hw n _ _ h j hj

/-- The probability of each ideal offspring ancestor equals its real
normalized weight. Joint independence must come from the random source. -/
theorem real_resample_marginal (n j : Nat) (w : Nat → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : 0 < realPrefix w n) (hj : j < n) :
    (volume : Measure ℝ) {u | 0 ≤ u ∧ u < 1 ∧ realSelect w n (u*realPrefix w n) = some j} =
      ENNReal.ofReal (w j / realPrefix w n) := real_select_uniform_mass w hw n j ht hj

end AxiomInfer.SMC

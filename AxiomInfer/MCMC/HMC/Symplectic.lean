import AxiomInfer.MCMC.HMC.Specification
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

namespace AxiomInfer.HMC

theorem dot_add_left {d : Nat} (a b c : Vec d) :
    dot (a+b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {d : Nat} (a b c : Vec d) :
    dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_comm {d : Nat} (a b : Vec d) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Canonical symplectic form on position/momentum tangent vectors. -/
noncomputable def omega {d : Nat} (u v : Phase (Vec d)) : ℝ :=
  dot u.1 v.2 - dot v.1 u.2

/-- Symmetry of a derivative under the coordinate inner product. The
Hessian and inverse mass must separately discharge this condition. -/
def SymmetricDerivative {d : Nat} (A : Vec d →L[ℝ] Vec d) : Prop :=
  ∀ x y, dot x (A y) = dot y (A x)

def PreservesOmega {d : Nat} (A : Phase (Vec d) →L[ℝ] Phase (Vec d)) : Prop :=
  ∀ u v, omega (A u) (A v) = omega u v

noncomputable def kickDerivative {d : Nat} (A : Vec d →L[ℝ] Vec d) :
    Phase (Vec d) →L[ℝ] Phase (Vec d) :=
  (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).prod
    (ContinuousLinearMap.snd ℝ (Vec d) (Vec d) +
      A.comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)))

noncomputable def driftDerivative {d : Nat} (A : Vec d →L[ℝ] Vec d) :
    Phase (Vec d) →L[ℝ] Phase (Vec d) :=
  (ContinuousLinearMap.fst ℝ (Vec d) (Vec d) +
      A.comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))).prod
    (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))

theorem kick_derivative_apply {d : Nat} (A : Vec d →L[ℝ] Vec d) (u : Phase (Vec d)) :
    kickDerivative A u = kick A u := rfl

theorem drift_derivative_apply {d : Nat} (A : Vec d →L[ℝ] Vec d) (u : Phase (Vec d)) :
    driftDerivative A u = drift A u := rfl

theorem kick_symplectic {d : Nat} (A : Vec d →L[ℝ] Vec d) (h : SymmetricDerivative A) :
    PreservesOmega (kickDerivative A) := by
  intro u v
  rw [kick_derivative_apply, kick_derivative_apply]
  simp only [omega, kick, dot_add_right]
  rw [h u.1 v.1]
  ring

theorem drift_symplectic {d : Nat} (A : Vec d →L[ℝ] Vec d) (h : SymmetricDerivative A) :
    PreservesOmega (driftDerivative A) := by
  intro u v
  rw [drift_derivative_apply, drift_derivative_apply]
  simp only [omega, drift, dot_add_left]
  rw [dot_comm (A u.2) v.2, dot_comm (A v.2) u.2, h v.2 u.2]
  ring

theorem omega_comp {d : Nat} (A B : Phase (Vec d) →L[ℝ] Phase (Vec d))
    (ha : PreservesOmega A) (hb : PreservesOmega B) : PreservesOmega (A.comp B) := by
  intro u v
  change omega (A (B u)) (A (B v)) = omega u v
  rw [ha, hb]

/-- These are derivatives of the actual shears, not disconnected matrices. -/
theorem kick_hasFDerivAt {d : Nat} (g : Vec d → Vec d) (z : Phase (Vec d))
    (A : Vec d →L[ℝ] Vec d) (h : HasFDerivAt g A z.1) :
    HasFDerivAt (kick g) (kickDerivative A) z := by
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  exact hf.prodMk (hs.add (h.comp z hf))

theorem drift_hasFDerivAt {d : Nat} (v : Vec d → Vec d) (z : Phase (Vec d))
    (A : Vec d →L[ℝ] Vec d) (h : HasFDerivAt v A z.2) :
    HasFDerivAt (drift v) (driftDerivative A) z := by
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  exact (hf.add (h.comp z hs)).prodMk hs

/-- Actual exact leapfrog derivative is symplectic when the kick and drift
Jacobians are symmetric at the three evaluation points. -/
theorem leapfrog_symplectic {d : Nat} (g v : Vec d → Vec d) (z : Phase (Vec d))
    (G₁ V G₂ : Vec d →L[ℝ] Vec d)
    (hg₁ : HasFDerivAt g G₁ z.1)
    (hv : HasFDerivAt v V (kick g z).2)
    (hg₂ : HasFDerivAt g G₂ (drift v (kick g z)).1)
    (sg₁ : SymmetricDerivative G₁) (sv : SymmetricDerivative V) (sg₂ : SymmetricDerivative G₂) :
    ∃ D : Phase (Vec d) →L[ℝ] Phase (Vec d), HasFDerivAt (leapfrog g v) D z ∧ PreservesOmega D := by
  let K₁ := kickDerivative G₁
  let K₂ := kickDerivative G₂
  let D := driftDerivative V
  refine ⟨K₂.comp (D.comp K₁), ?_, ?_⟩
  · exact (kick_hasFDerivAt g _ G₂ hg₂).comp z
      ((drift_hasFDerivAt v _ V hv).comp z (kick_hasFDerivAt g z G₁ hg₁))
  · exact omega_comp _ _ (kick_symplectic G₂ sg₂)
      (omega_comp _ _ (drift_symplectic V sv) (kick_symplectic G₁ sg₁))

/-- Whole trajectory, under pointwise differentiability and symmetry. -/
theorem integrate_symplectic {d : Nat} (g v : Vec d → Vec d)
    (G V : Vec d → (Vec d →L[ℝ] Vec d))
    (hg : ∀ q, HasFDerivAt g (G q) q) (hv : ∀ p, HasFDerivAt v (V p) p)
    (sg : ∀ q, SymmetricDerivative (G q)) (sv : ∀ p, SymmetricDerivative (V p))
    (n : Nat) (z : Phase (Vec d)) :
    ∃ D : Phase (Vec d) →L[ℝ] Phase (Vec d), HasFDerivAt (integrate g v n) D z ∧ PreservesOmega D := by
  induction n with
  | zero =>
    refine ⟨ContinuousLinearMap.id ℝ _, ?_, ?_⟩
    · exact hasFDerivAt_id z
    · intro u v
      rfl
  | succ n ih =>
    obtain ⟨D, hd, sd⟩ := ih
    let w := integrate g v n z
    obtain ⟨L, hl, sl⟩ := leapfrog_symplectic g v w
      (G w.1) (V (kick g w).2) (G (drift v (kick g w)).1)
      (hg _) (hv _) (hg _) (sg _) (sv _) (sg _)
    exact ⟨L.comp D, hl.comp z hd, omega_comp L D sl sd⟩

end AxiomInfer.HMC

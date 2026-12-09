import AxiomInfer.MCMC.RMHMC.LocalCertificate
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics Filter
open scoped Topology

/-- A certified contraction bound gives an invertible linearization of
    the fixed-point residual, even though the nonlinear map need not be
    a contraction everywhere. -/
theorem contraction_residual_invertible {d : Nat} (L : Vec d →L[ℝ] Vec d)
    (h : ‖L‖ < 1) : (ContinuousLinearMap.id ℝ (Vec d) - L).IsInvertible := by
  let u := Units.oneSub L h
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (↑u⁻¹ : Vec d →L[ℝ] Vec d))
  · change (↑u : Vec d →L[ℝ] Vec d) * ↑u⁻¹ = 1
    exact u.val_inv
  · change (↑u⁻¹ : Vec d →L[ℝ] Vec d) * ↑u = 1
    exact u.inv_val

/-- In particular, the executable row-norm certificate suffices to
    establish invertibility at any root covered by its Jacobian box. -/
theorem certified_residual_invertible {d : Nat} (L : Vec d →L[ℝ] Vec d)
    (J : Fin d → Fin d → RatInterval) (c : ℚ) (hc : 0 ≤ c) (h1 : c < 1)
    (hJ : ∀ i j, Contains (J i j).real (L (Pi.single j (1 : ℝ)) i))
    (hr : ∀ i, jacobianRowBound J i ≤ c) :
    (ContinuousLinearMap.id ℝ (Vec d) - L).IsInvertible :=
  contraction_residual_invertible L ((jacobian_norm_bound L J c hc hJ hr).trans_lt (by exact_mod_cast h1))

/-- A smooth parameterized contraction has a differentiable *local*
    fixed-point chart. The final clause is essential: it identifies any
    nearby solution of the same equation with this chart. No assertion
    of global root uniqueness is used. -/
theorem local_fixed_point_chart {d : Nat} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (F : E × Vec d → Vec d) (D : E × Vec d →L[ℝ] Vec d) (x : E) (r : Vec d)
    (hF : HasStrictFDerivAt F D (x,r)) (hr : F (x,r) = r)
    (hc : ‖D.comp (ContinuousLinearMap.inr ℝ E (Vec d))‖ < 1) :
    ∃ (ψ : E → Vec d) (J : E →L[ℝ] Vec d), ψ x = r ∧ HasStrictFDerivAt ψ J x ∧
      (∀ᶠ y in 𝓝 x, F (y,ψ y) = ψ y) ∧
      (∀ᶠ w in 𝓝 (x,r), F w = w.2 ↔ ψ w.1 = w.2) := by
  let R : E × Vec d → Vec d := fun w => w.2 - F w
  let L : E × Vec d →L[ℝ] Vec d := ContinuousLinearMap.snd ℝ E (Vec d) - D
  have hR : HasStrictFDerivAt R L (x,r) := hasStrictFDerivAt_snd.sub hF
  have hL : L.comp (ContinuousLinearMap.inr ℝ E (Vec d)) =
      ContinuousLinearMap.id ℝ (Vec d) - D.comp (ContinuousLinearMap.inr ℝ E (Vec d)) := by
    ext v i
    rfl
  have hinv : (L.comp (ContinuousLinearMap.inr ℝ E (Vec d))).IsInvertible := by
    rw [hL]
    exact contraction_residual_invertible _ hc
  let ψ := hR.implicitFunctionOfProdDomain hinv
  have he := hR.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hψ : ψ x = r := (he.self_of_nhds).mp rfl
  have hz : R (x,r) = 0 := by simp [R,hr]
  refine ⟨ψ,_,hψ,hR.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv,?_,?_⟩
  · filter_upwards [hR.eventually_apply_implicitFunctionOfProdDomain hinv] with y hy
    change R (y,ψ y) = R (x,r) at hy
    rw [hz] at hy
    exact (sub_eq_zero.mp hy).symm
  · filter_upwards [he] with w hw
    change R w = R (x,r) ↔ ψ w.1 = w.2 at hw
    rw [hz] at hw
    simpa [R,sub_eq_zero,eq_comm] using hw

/-- If a selected root stays near the local chart and satisfies the same
    equation, the chart derivative is its derivative within the selection
    region. The selector may change discontinuously outside that region. -/
theorem local_selected_root_derivative {d : Nat} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (F : E × Vec d → Vec d) (D : E × Vec d →L[ℝ] Vec d) (x : E) (r : Vec d)
    (hF : HasStrictFDerivAt F D (x,r)) (hr : F (x,r) = r)
    (hc : ‖D.comp (ContinuousLinearMap.inr ℝ E (Vec d))‖ < 1)
    (S : Set E) (select : E → Vec d) (hs : select x = r)
    (hcont : ContinuousWithinAt select S x)
    (hroot : ∀ᶠ y in 𝓝[S] x, F (y,select y) = select y) :
    ∃ J : E →L[ℝ] Vec d, HasFDerivWithinAt select J S x := by
  obtain ⟨ψ,J,hψ,hder,_,huniq⟩ := local_fixed_point_chart F D x r hF hr hc
  have ht : Tendsto (fun y => (y,select y)) (𝓝[S] x) (𝓝 (x,r)) := by
    have h := continuousWithinAt_id.prodMk hcont
    simpa [ContinuousWithinAt,hs] using h
  have he : select =ᶠ[𝓝[S] x] ψ := by
    filter_upwards [ht.eventually huniq,hroot] with y hy hfix
    exact (hy.mp hfix).symm
  exact ⟨J,hder.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq he (hs.trans hψ.symm)⟩

end AxiomInfer.RMHMC

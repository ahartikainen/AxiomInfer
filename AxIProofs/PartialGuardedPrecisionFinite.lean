import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.RMHMC.TransitionFinish
import AxIProofs.PartialGuardedExcludedEventually
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

theorem partial_guarded_precision_finite {d : Nat} (E : Nat → Phase (BoxVec d) → Option RatInterval)
    (a b : Nat → Phase (BoxVec d)) (u A B : Nat → RatInterval)
    (probe : Nat → Option (Option (Phase (BoxVec d)))) (x y z : ℝ)
    (hp : (∀ᶠ p in atTop, probe p = some none) ∨
      ((∀ᶠ p in atTop, probe p = some (some (b p))) ∧
       (∀ᶠ p in atTop, E p (a p) = some (A p)) ∧ (∀ᶠ p in atTop, E p (b p) = some (B p))))
    (hu : TighteningScalar u x) (ha : TighteningScalar A y) (hb : TighteningScalar B z)
    (hne : x ≠ min 0 (y-z)) :
    ∃ k p out, guardedPrecisionSearch (fun p => partialGuardedFinish (E p) (a p) (u p) (probe p))
      (List.range (k+1)) = some (p,out) := by
  apply guarded_precision_search_finite
  rcases hp with he | ⟨hprobe,hA,hB⟩
  · filter_upwards [partial_guarded_excluded_eventually E a u probe he] with p h
    simp [h]
  · exact partial_guarded_admitted_eventually E a b u A B probe x y z hprobe hA hB hu ha hb hne

end AxiomInfer.RMHMC

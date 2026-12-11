import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import AxiomInfer.MCMC.HMC.Leapfrog
import AxIProofs.Bank3HmcScalarKickError
import AxIProofs.Bank3HmcScalarDriftError
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_hmc_scalar_leapfrog_error (g gHat v vHat : ℝ → ℝ) (z zHat : AxiomInfer.HMC.Phase ℝ) (Lg Lv eg ev eq ep : ℝ)
    (hg : 0 ≤ Lg) (hv : 0 ≤ Lv) (hq : |zHat.1-z.1| ≤ eq) (hp : |zHat.2-z.2| ≤ ep)
    (hG : ∀ x y, |g x-g y| ≤ Lg*|x-y|) (hV : ∀ x y, |v x-v y| ≤ Lv*|x-y|)
    (ha : ∀ x, |gHat x-g x| ≤ eg) (hb : ∀ x, |vHat x-v x| ≤ ev) :
    let p1 := ep+eg+Lg*eq
    let q1 := eq+ev+Lv*p1
    |(AxiomInfer.HMC.leapfrog gHat vHat zHat).1-(AxiomInfer.HMC.leapfrog g v z).1| ≤ q1 ∧
    |(AxiomInfer.HMC.leapfrog gHat vHat zHat).2-(AxiomInfer.HMC.leapfrog g v z).2| ≤ p1+eg+Lg*q1 := by
  dsimp only
  let a := AxiomInfer.HMC.kick g z
  let aHat := AxiomInfer.HMC.kick gHat zHat
  let b := AxiomInfer.HMC.drift v a
  let bHat := AxiomInfer.HMC.drift vHat aHat
  have h1 : |aHat.2-a.2| ≤ ep+eg+Lg*eq := bank3_hmc_scalar_kick_error g gHat z.1 zHat.1 z.2 zHat.2 Lg eg eq ep hg hq hp (hG _ _) (ha _)
  have h2 : |bHat.1-b.1| ≤ eq+ev+Lv*(ep+eg+Lg*eq) :=
    bank3_hmc_scalar_drift_error v vHat a.1 aHat.1 a.2 aHat.2 Lv ev eq _ hv hq h1 (hV _ _) (hb _)
  have h3 : |(AxiomInfer.HMC.kick gHat bHat).2-(AxiomInfer.HMC.kick g b).2| ≤ (ep+eg+Lg*eq)+eg+Lg*(eq+ev+Lv*(ep+eg+Lg*eq)) :=
    bank3_hmc_scalar_kick_error g gHat b.1 bHat.1 b.2 bHat.2 Lg eg _ _ hg h2 h1 (hG _ _) (ha _)
  exact ⟨h2,h3⟩

end AxiomInfer.Bank3

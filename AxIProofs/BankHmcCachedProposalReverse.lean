import AxiomInfer.MCMC.HMC.Cached
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank_hmc_cached_proposal_reverse {T : Type*} [AddCommGroup T] (g v : T → T) (odd : ∀ p, v (-p) = -v p) (n : Nat) (z : Phase T) :
    flip (cachedIntegrate g v n (initializeCache g (flip (cachedIntegrate g v n (initializeCache g z)).phase))).phase = z := by
  rw [cached_integrate_eq _ _ _ _ (initialize_valid _ _), cached_integrate_eq _ _ _ _ (initialize_valid _ _)]
  exact proposal_involutive g v odd n z

end AxiomInfer.HMC

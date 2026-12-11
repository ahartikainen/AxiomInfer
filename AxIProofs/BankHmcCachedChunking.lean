import AxiomInfer.MCMC.HMC.Cached
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank_hmc_cached_chunking {T : Type*} [AddCommGroup T] (g v : T → T) (a b : Nat) (z : CachedPhase T) :
    cachedIntegrate g v (a+b) z = cachedIntegrate g v b (cachedIntegrate g v a z) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change cachedStep g v (cachedIntegrate g v (a+b) z) = cachedStep g v (cachedIntegrate g v b (cachedIntegrate g v a z))
    rw [ih]

end AxiomInfer.HMC

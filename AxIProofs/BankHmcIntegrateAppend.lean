import AxiomInfer.MCMC.HMC.Leapfrog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank_hmc_integrate_append {T : Type*} [AddCommGroup T] (g v : T → T) (a b : Nat) (z : Phase T) :
    integrate g v (a+b) z = integrate g v b (integrate g v a z) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change leapfrog g v (integrate g v (a+b) z) = leapfrog g v (integrate g v b (integrate g v a z))
    rw [ih]

end AxiomInfer.HMC

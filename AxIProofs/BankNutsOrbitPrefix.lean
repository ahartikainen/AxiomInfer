import AxiomInfer.MCMC.NUTS.TreeBuilder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.NUTS



theorem bank_nuts_orbit_prefix {T : Type*} (step : T → T) (n m : Nat) (s : T) :
    (orbit step (n+m) s).take n = orbit step n s := by
  rw [orbit_add]
  exact List.take_left' (orbit_length step n s)

end AxiomInfer.NUTS

import AxiomInfer.SMC.RealResampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_ancestor_refinement_transitive (a b c : Option Nat) (h : AncestorRefines a b) (h' : AncestorRefines b c) : AncestorRefines a c := by
  intro j hj
  exact h' j (h j hj)

end AxiomInfer.SMC

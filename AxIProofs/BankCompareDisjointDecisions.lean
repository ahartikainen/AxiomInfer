import AxiomInfer.Numerics.Precision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_compare_disjoint_decisions (a b c d : Enclosure) (x y : ℝ)
    (ha : Contains a x) (hb : Contains b y) (hc : Contains c x) (hd : Contains d y)
    (h : compare a b = .accept) : compare c d ≠ .reject := by
  intro hr
  exact (not_lt_of_ge (accept_sound ha hb h)) (reject_sound hc hd hr)

end AxiomInfer.Numerics

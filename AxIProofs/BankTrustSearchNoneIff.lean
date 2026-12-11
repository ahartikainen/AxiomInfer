import AxiomInfer.Optimization.TrustRegion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank_trust_search_none_iff {d : Nat} (radius eta : ℚ) (eval model : QPoint d → AxiomInfer.Numerics.RatInterval) (x : QPoint d) (ss : List (QPoint d)) :
    trustSearch radius eta eval model x ss = none ↔ ∀ s ∈ ss, trustCertificate radius eta (squaredNormQ s) (model s) (eval x) (eval (move x s 1)) = false := by
  induction ss with
  | nil => simp [trustSearch]
  | cons a as ih => cases h : trustCertificate radius eta (squaredNormQ a) (model a) (eval x) (eval (move x a 1)) <;> simp [trustSearch,h,ih]

end AxiomInfer.Optimization

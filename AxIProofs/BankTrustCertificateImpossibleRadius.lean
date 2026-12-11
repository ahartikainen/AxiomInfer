import AxiomInfer.Optimization.TrustRegion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Optimization



theorem bank_trust_certificate_impossible_radius (r eta normSq : ℚ) (predicted old new : AxiomInfer.Numerics.RatInterval) (h : r^2 < normSq) :
    trustCertificate r eta normSq predicted old new = false := by
  simp [trustCertificate,not_le.mpr h]

end AxiomInfer.Optimization

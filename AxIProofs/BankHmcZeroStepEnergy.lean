import AxiomInfer.MCMC.HMC.Specification
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank_hmc_zero_step_energy {d : Nat} (model : AxiomInfer.Model d) (eps : ℝ) (grad velocity : AxiomInfer.Vec d → AxiomInfer.Vec d)
    (odd : ∀ p, velocity (-p) = -velocity p) (z : Phase (AxiomInfer.Vec d)) :
    logAcceptance (energy model velocity z) (energy model velocity (trajectoryProposal eps 0 grad velocity z)) = 0 := by
  simp only [trajectoryProposal, integrate, energy_flip model velocity odd, logAcceptance_equal]

end AxiomInfer.HMC

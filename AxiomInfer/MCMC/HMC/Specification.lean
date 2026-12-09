import AxiomInfer.Core.Model
import AxiomInfer.MCMC.HMC.Leapfrog

set_option autoImplicit false
open scoped BigOperators

namespace AxiomInfer.HMC

noncomputable def dot {d : Nat} (a b : Vec d) : ℝ := ∑ i, a i * b i

/-- The velocity oracle represents multiplication by a fixed inverse mass.
Positive definiteness, Gaussian momentum law and volume preservation are
separate obligations for a complete continuous HMC kernel. -/
noncomputable def energy {d : Nat} (model : Model d) (velocity : Vec d → Vec d)
    (z : Phase (Vec d)) : ℝ := -model.logDensity z.1 + dot z.2 (velocity z.2) / 2

theorem energy_flip {d : Nat} (model : Model d) (velocity : Vec d → Vec d)
    (odd : ∀ p, velocity (-p) = -velocity p) (z : Phase (Vec d)) :
    energy model velocity (flip z) = energy model velocity z := by
  rcases z with ⟨q, p⟩
  unfold energy flip dot
  simp [odd]

noncomputable def halfKick {d : Nat} (eps : ℝ) (grad : Vec d → Vec d)
    (q : Vec d) : Vec d := fun i => eps / 2 * grad q i

noncomputable def fullDrift {d : Nat} (eps : ℝ) (velocity : Vec d → Vec d)
    (p : Vec d) : Vec d := fun i => eps * velocity p i

theorem fullDrift_odd {d : Nat} (eps : ℝ) (velocity : Vec d → Vec d)
    (odd : ∀ p, velocity (-p) = -velocity p) (p : Vec d) :
    fullDrift eps velocity (-p) = -fullDrift eps velocity p := by
  funext i
  simp [fullDrift, odd]

noncomputable def trajectoryProposal {d : Nat} (eps : ℝ) (steps : Nat)
    (grad velocity : Vec d → Vec d) (z : Phase (Vec d)) : Phase (Vec d) :=
  flip (integrate (halfKick eps grad) (fullDrift eps velocity) steps z)

theorem trajectory_involutive {d : Nat} (eps : ℝ) (steps : Nat)
    (grad velocity : Vec d → Vec d) (odd : ∀ p, velocity (-p) = -velocity p)
    (z : Phase (Vec d)) :
    trajectoryProposal eps steps grad velocity (trajectoryProposal eps steps grad velocity z) = z :=
  proposal_involutive (halfKick eps grad) (fullDrift eps velocity)
    (fullDrift_odd eps velocity odd) steps z

noncomputable def logAcceptance (oldEnergy newEnergy : ℝ) : ℝ :=
  min 0 (oldEnergy - newEnergy)

theorem logAcceptance_nonpos (oldEnergy newEnergy : ℝ) :
    logAcceptance oldEnergy newEnergy ≤ 0 := min_le_left _ _

theorem logAcceptance_equal (energyValue : ℝ) :
    logAcceptance energyValue energyValue = 0 := by simp [logAcceptance]

end AxiomInfer.HMC

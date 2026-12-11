import AxiomInfer.MCMC.HMC.Gaussian
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank2_hmc_kinetic_zero_iff {d : Nat} (m : DiagonalMass d) (p : Vec d) : dot p (diagonalVelocity m p)/2 = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext i
    by_contra hn
    exact (ne_of_gt (diagonal_kinetic_positive m p i hn)) h
  · rintro rfl
    simp [dot,diagonalVelocity]

end AxiomInfer.HMC

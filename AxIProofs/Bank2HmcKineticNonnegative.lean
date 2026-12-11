import AxiomInfer.MCMC.HMC.Gaussian
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank2_hmc_kinetic_nonnegative {d : Nat} (m : DiagonalMass d) (p : Vec d) : 0 ≤ dot p (diagonalVelocity m p)/2 := by
  apply div_nonneg _ (by norm_num)
  unfold dot diagonalVelocity
  apply Finset.sum_nonneg
  intro i _
  rw [← mul_div_assoc, ← pow_two]
  positivity

end AxiomInfer.HMC

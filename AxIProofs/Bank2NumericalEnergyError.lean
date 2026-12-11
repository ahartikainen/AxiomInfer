import AxiomInfer.MCMC.HMC.Specification
import AxIProofs.AadErrorMul
import AxIProofs.AadErrorFiniteSum
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.HMC



theorem bank2_numerical_energy_error {d : Nat} (p v pHat vHat ep ev : Vec d)
    (hp : ∀ i, |pHat i-p i| ≤ ep i) (hv : ∀ i, |vHat i-v i| ≤ ev i) :
    |dot pHat vHat-dot p v| ≤ ∑ i, (|pHat i| * ev i+|v i| * ep i) := by
  unfold dot
  apply AxiomADBatch.L4Wave1.error_finite_sum
  intro i
  exact AxiomADBatch.L4Wave1.error_mul _ _ _ _ _ _ (hp i) (hv i)

end AxiomInfer.HMC

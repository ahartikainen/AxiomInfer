import AxiomInfer.Variational.ELBO
import AxIProofs.AadErrorMul
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Variational



theorem bank2_vi_affine_scale_error {d : Nat} (mu sigma eps muHat sigmaHat epsHat eMu eSigma eEps : Fin d → ℝ)
    (hm : ∀ i, |muHat i-mu i| ≤ eMu i) (hs : ∀ i, |sigmaHat i-sigma i| ≤ eSigma i)
    (he : ∀ i, |epsHat i-eps i| ≤ eEps i) (i : Fin d) :
    |reparameterize muHat sigmaHat epsHat i-reparameterize mu sigma eps i| ≤
      eMu i+(|sigmaHat i| * eEps i+|eps i| * eSigma i) := by
  unfold reparameterize
  rw [show muHat i+sigmaHat i*epsHat i-(mu i+sigma i*eps i)=(muHat i-mu i)+(sigmaHat i*epsHat i-sigma i*eps i) by ring]
  exact (abs_add_le ..).trans (add_le_add (hm i) (AxiomADBatch.L4Wave1.error_mul _ _ _ _ _ _ (hs i) (he i)))

end AxiomInfer.Variational

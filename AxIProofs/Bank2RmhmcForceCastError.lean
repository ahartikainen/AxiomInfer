import AxIProofs.AadErrorRoundCompose
import Mathlib.Basic.Real.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.RMHMC



theorem bank2_rmhmc_force_cast_error (nativeForce providerForce exactForce nativeRound providerError : ℝ)
    (h1 : |nativeForce-providerForce| ≤ nativeRound) (h2 : |providerForce-exactForce| ≤ providerError) :
    |nativeForce-exactForce| ≤ nativeRound+providerError := by
  exact AxiomADBatch.L4Wave1.error_round_compose _ _ _ _ _ h1 h2

end AxiomInfer.RMHMC

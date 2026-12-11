import AxiomInfer.SMC.ParticleStep
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank2_smc_particle_batch_failed_lane {n d : Nat} (A : AxiomInfer.Finite.IntegerProposal n) (Q : AxiomInfer.Finite.IntegerProposal d)
    (pop : Fin n → Fin d) (ancestors mutations : Fin n → Nat) (i : Fin n)
    (h : offspringStep A Q pop i (ancestors i) (mutations i) = none) : particleBatch A Q pop ancestors mutations = none := by
  cases he : particleBatch A Q pop ancestors mutations with
  | none => rfl
  | some out =>
    have hs := particle_batch_refines A Q pop out ancestors mutations he i
    rw [h] at hs
    contradiction

end AxiomInfer.SMC

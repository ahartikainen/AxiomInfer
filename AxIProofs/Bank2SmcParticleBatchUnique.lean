import AxiomInfer.SMC.ParticleStep
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank2_smc_particle_batch_unique {n d : Nat} (A : AxiomInfer.Finite.IntegerProposal n) (Q : AxiomInfer.Finite.IntegerProposal d)
    (pop out out' : Fin n → Fin d) (ancestors mutations : Fin n → Nat)
    (h : particleBatch A Q pop ancestors mutations = some out)
    (h' : ∀ i, offspringStep A Q pop i (ancestors i) (mutations i) = some (out' i)) : out = out' := by
  funext i
  exact Option.some.inj ((particle_batch_refines A Q pop out ancestors mutations h i).symm.trans (h' i))

end AxiomInfer.SMC

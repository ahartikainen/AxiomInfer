import AxiomInfer.SMC.ParticleStep
import AxiomInfer.Execution.CertifiedBatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_smc_batch_schedule {n d : Nat} (A : AxiomInfer.Finite.IntegerProposal n) (Q : AxiomInfer.Finite.IntegerProposal d)
    (pop : Fin n → Fin d) (ancestors mutations : Fin n → Nat) (out gathered : Fin n → Fin d)
    (order inverse : Fin n → Fin n) (ho : ∀ i, order (inverse i) = i)
    (h : AxiomInfer.SMC.particleBatch A Q pop ancestors mutations = some out)
    (hg : AxiomInfer.Execution.certifiedBatch order inverse (fun _ => true)
      (fun i _ (r : Nat × Nat) => AxiomInfer.SMC.offspringStep A Q pop i r.1 r.2)
      pop (fun i => (ancestors i,mutations i)) = some gathered) : out = gathered := by
  funext i
  have ha := AxiomInfer.SMC.particle_batch_refines A Q pop out ancestors mutations h i
  have hb := AxiomInfer.Execution.certified_batch_refines order inverse ho (fun _ => true)
    (fun j _ (r : Nat × Nat) => AxiomInfer.SMC.offspringStep A Q pop j r.1 r.2)
    pop gathered (fun j => (ancestors j,mutations j)) hg i
  simp [AxiomInfer.Execution.certifiedLane] at hb
  exact Option.some.inj (ha.symm.trans hb)

end AxiomInfer.Bank3

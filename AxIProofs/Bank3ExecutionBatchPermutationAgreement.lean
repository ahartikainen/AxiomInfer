import AxiomInfer.Execution.CertifiedBatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_execution_batch_permutation_agreement {S R : Type*} {n : Nat} (o1 i1 o2 i2 : Fin n → Fin n)
    (h1 : ∀ i, o1 (i1 i) = i) (h2 : ∀ i, o2 (i2 i) = i) (active : Fin n → Bool)
    (step : Fin n → S → R → Option S) (xs out1 out2 : Fin n → S) (random : Fin n → R)
    (ha : AxiomInfer.Execution.certifiedBatch o1 i1 active step xs random = some out1)
    (hb : AxiomInfer.Execution.certifiedBatch o2 i2 active step xs random = some out2) : out1 = out2 := by
  funext i
  have a := AxiomInfer.Execution.certified_batch_refines o1 i1 h1 active step xs out1 random ha i
  have b := AxiomInfer.Execution.certified_batch_refines o2 i2 h2 active step xs out2 random hb i
  exact Option.some.inj (a.symm.trans b)

end AxiomInfer.Bank3

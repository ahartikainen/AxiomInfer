import AxiomInfer.Execution.FiniteBatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_ad_tape_full_key {T : Type*} (t : AxiomInfer.Execution.NumericalTape T) (k : AxiomInfer.Execution.TapeKey) (input : Array ℚ) (v : T)
    (h : AxiomInfer.Execution.lookupTape t k input = some v) :
    t.key.modelRevision = k.modelRevision ∧ t.key.order = k.order ∧ t.key.device = k.device ∧ t.key.precision = k.precision ∧ t.input = input := by
  obtain ⟨hk,hi,_⟩ := AxiomInfer.Execution.lookup_tape_sound t k input v h
  exact ⟨congrArg AxiomInfer.Execution.TapeKey.modelRevision hk,congrArg AxiomInfer.Execution.TapeKey.order hk,congrArg AxiomInfer.Execution.TapeKey.device hk,congrArg AxiomInfer.Execution.TapeKey.precision hk,hi⟩

end AxiomInfer.Bank3

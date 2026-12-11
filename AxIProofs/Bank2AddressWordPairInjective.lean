import AxiomInfer.Execution.BoundedRandom
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_address_word_pair_injective (radix r c t p r' c' t' p' draw draw' : Nat) (w1 w2 : UInt64)
    (h1 : packPair radix r c = some w1) (h2 : packPair radix t p = some w2)
    (h1' : packPair radix r' c' = some w1) (h2' : packPair radix t' p' = some w2)
    (hd : draw = draw') : address r c t p draw = address r' c' t' p' draw' := by
  obtain ⟨hr,hc⟩ := pack_pair_injective radix r c r' c' w1 h1 h1'
  obtain ⟨ht,hp⟩ := pack_pair_injective radix t p t' p' w2 h2 h2'
  rw [hr,hc,ht,hp,hd]

end AxiomInfer.Execution

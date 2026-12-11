import AxiomInfer.Execution.BoundedRandom
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_address_word_pair_decode (radix run chain transition purpose draw : Nat) (w1 w2 : UInt64)
    (h1 : packPair radix run chain = some w1) (h2 : packPair radix transition purpose = some w2) :
    address (w1.toNat/radix) (w1.toNat%radix) (w2.toNat/radix) (w2.toNat%radix) draw =
      address run chain transition purpose draw := by
  obtain ⟨h11,h12⟩ := pack_pair_decode radix run chain w1 h1
  obtain ⟨h21,h22⟩ := pack_pair_decode radix transition purpose w2 h2
  rw [h11,h12,h21,h22]

end AxiomInfer.Execution

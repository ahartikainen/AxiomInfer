import AxiomInfer.Numerics.LocalBinaryRound
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_numerics_mixed_round_error (p q : AxiomInfer.Numerics.Precision) (e f : Int) (x : ℚ) (a b : AxiomInfer.Numerics.BinaryValue)
    (ha : AxiomInfer.Numerics.roundLocal p e x = some a)
    (hb : AxiomInfer.Numerics.roundLocal q f a.value = some b) :
    |b.value-x| ≤ AxiomInfer.Numerics.quantum f/2+AxiomInfer.Numerics.quantum e/2 := by
  rw [show b.value-x = (b.value-a.value)+(a.value-x) by ring]
  exact (abs_add_le ..).trans (add_le_add (AxiomInfer.Numerics.round_local_error q f a.value b hb) (AxiomInfer.Numerics.round_local_error p e x a ha))

end AxiomInfer.Bank3

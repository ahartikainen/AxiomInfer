import AxiomInfer.Execution.BoundedRandom
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_rng_pack_pair_total (radix high low : Nat) :
    (∃ w, AxiomInfer.Execution.packPair radix high low = some w) ↔ low < radix ∧ high*radix+low < 2^64 := by
  unfold AxiomInfer.Execution.packPair
  split <;> simp_all

end AxiomInfer.Bank3

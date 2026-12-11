import AxiomInfer.Execution.BoundedRandom
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_address_counter_overflow (transition radix purpose : Nat) (h : 2^64 ≤ transition*radix+purpose) : packPair radix transition purpose = none := by
  unfold packPair
  split
  next hc => omega
  next => rfl

end AxiomInfer.Execution

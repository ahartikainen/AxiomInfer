import AxiomInfer.Execution.BoundedRandom
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank2_bounded_rank_exact_divisibility (capacity bound word : Nat) (hb : 0 < bound) (hw : word < capacity) (hd : bound ∣ capacity) :
    boundedRank capacity bound word = some (word%bound) := by
  have he : capacity/bound*bound = capacity := Nat.div_mul_cancel hd
  simp [boundedRank,hb,he,hw]

end AxiomInfer.Execution

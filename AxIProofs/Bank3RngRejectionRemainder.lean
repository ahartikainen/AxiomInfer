import AxiomInfer.Execution.BoundedRandom
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_rng_rejection_remainder (capacity bound : Nat) (hb : 0 < bound) :
    capacity-capacity/bound*bound = capacity%bound ∧ capacity-capacity/bound*bound < bound := by
  have h := Nat.div_add_mod' capacity bound
  have hm := Nat.mod_lt capacity hb
  omega

end AxiomInfer.Bank3

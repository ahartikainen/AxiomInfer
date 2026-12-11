import AxiomInfer.MCMC.NUTS.NumericalTree
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_nuts_merge_rank_association (a b c : List Nat) (r : Nat) :
    AxiomInfer.NUTS.mergeRank (a++b) c r = AxiomInfer.NUTS.mergeRank a (b++c) r := by
  rw [AxiomInfer.NUTS.merge_rank_eq_flat,AxiomInfer.NUTS.merge_rank_eq_flat,List.append_assoc]

end AxiomInfer.Bank3

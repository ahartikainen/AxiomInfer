import Mathlib.Data.Fin.Basic
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace AxiomInfer.Bank3



theorem bank3_native_nonoverlap_slices (start1 count1 start2 count2 : Nat) (h : start1+count1 ≤ start2) (i : Fin count1) (j : Fin count2) : start1+i.val ≠ start2+j.val := by
  omega

end AxiomInfer.Bank3

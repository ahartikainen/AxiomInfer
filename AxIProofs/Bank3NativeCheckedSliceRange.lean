import Mathlib.Data.Fin.Basic
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace AxiomInfer.Bank3



theorem bank3_native_checked_slice_range (start count size : Nat) (h : start+count ≤ size) (i : Fin count) : start+i.val < size := by
  omega

end AxiomInfer.Bank3

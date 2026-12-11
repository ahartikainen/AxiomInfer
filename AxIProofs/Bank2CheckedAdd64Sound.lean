import AxiomInfer.Numerics.Word64
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Numerics

def bank2CheckedAdd64 (a b : Int64) : Option Int64 :=
  if fits64 (a.toInt+b.toInt) then some (a+b) else none

theorem bank2_checked_add64_sound (a b c : Int64) (h : bank2CheckedAdd64 a b = some c) : c.toInt = a.toInt+b.toInt := by
  unfold bank2CheckedAdd64 at h
  split at h
  next hf =>
    rw [← Option.some.inj h, Int64.toInt_add]
    exact Int.bmod_eq_of_le hf.1 hf.2
  next => contradiction

end AxiomInfer.Numerics

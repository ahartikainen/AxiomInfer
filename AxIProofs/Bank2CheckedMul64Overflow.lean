import AxiomInfer.Numerics.Word64
import AxIProofs.Bank2CheckedMul64Sound
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank2_checked_mul64_overflow (a b : Int64) : bank2CheckedMul64 a b = none ↔ ¬ fits64 (a.toInt*b.toInt) := by
  unfold bank2CheckedMul64
  split <;> simp_all

end AxiomInfer.Numerics

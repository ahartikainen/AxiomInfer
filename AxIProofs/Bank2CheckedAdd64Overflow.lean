import AxiomInfer.Numerics.Word64
import AxIProofs.Bank2CheckedAdd64Sound
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank2_checked_add64_overflow (a b : Int64) : bank2CheckedAdd64 a b = none ↔ ¬ fits64 (a.toInt+b.toInt) := by
  unfold bank2CheckedAdd64
  split <;> simp_all

end AxiomInfer.Numerics

import Mathlib.Data.Nat.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer



theorem bank2_native_checked_index_bound (rows cols i j : Nat) (hi : i < rows) (hj : j < cols) : i*cols+j < rows*cols := by
  calc
    i*cols+j < (i+1)*cols := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ rows*cols := Nat.mul_le_mul_right _ (by omega)

end AxiomInfer

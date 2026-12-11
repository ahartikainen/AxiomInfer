import Mathlib.Data.Nat.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer



theorem bank2_native_checked_index_roundtrip (cols i j : Nat) (hj : j < cols) : (i*cols+j)/cols = i ∧ (i*cols+j)%cols = j := by
  have hc : 0 < cols := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right j i hc, Nat.div_eq_of_lt hj, Nat.zero_add]
  · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

end AxiomInfer

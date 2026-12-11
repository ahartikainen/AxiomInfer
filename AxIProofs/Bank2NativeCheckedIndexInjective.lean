import Mathlib.Data.Nat.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer



theorem bank2_native_checked_index_injective (cols i j i' j' : Nat) (hj : j < cols) (hj' : j' < cols)
    (h : i*cols+j = i'*cols+j') : i = i' ∧ j = j' := by
  have hc : 0 < cols := by omega
  have h1 : (i*cols+j)/cols = i := by rw [Nat.add_comm, Nat.add_mul_div_right j i hc, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i'*cols+j')/cols = i' := by rw [Nat.add_comm, Nat.add_mul_div_right j' i' hc, Nat.div_eq_of_lt hj', Nat.zero_add]
  have he : i=i' := h1.symm.trans ((congrArg (fun x : Nat => x/cols) h).trans h2)
  subst i'
  exact ⟨rfl,Nat.add_left_cancel h⟩

end AxiomInfer

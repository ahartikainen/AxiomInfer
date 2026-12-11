import AxiomInfer.Numerics.NativeContract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Numerics



theorem bank_narrow64_exact_iff (x : Int) (y : Int64) : narrow64 x = some y ↔ y.toInt = x := by
  constructor
  · exact narrow64_some x y
  · intro h
    have hf : fits64 x := by rw [← h]; exact ⟨Int64.le_toInt y, Int64.toInt_lt y⟩
    unfold narrow64
    simp only [hf, ite_true]
    congr 1
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_ofInt_of_le hf.1 hf.2, h]

end AxiomInfer.Numerics

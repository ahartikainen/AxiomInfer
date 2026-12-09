import AxiomInfer.Numerics.Word64

set_option autoImplicit false
namespace AxiomInfer.Numerics

/-- All-input reference equivalence needed for a future native checked
subtraction primitive: success is exactly the mathematical result,
and failure is exactly nonrepresentability. This is not a Rust proof. -/
theorem checked_sub64_exact (a b : Int64) : checkedSub64 a b = narrow64 (a.toInt-b.toInt) := by
  cases h : checkedSub64 a b with
  | none => exact ((narrow64_none _).2 ((checked_sub64_none _ _).1 h)).symm
  | some c =>
    have he := checked_sub64_some a b c h
    have hf : fits64 (a.toInt-b.toInt) := by
      rw [← he]
      exact ⟨Int64.le_toInt c,Int64.toInt_lt c⟩
    unfold narrow64
    rw [if_pos hf]
    congr 1
    exact Int64.toInt_inj.mp (by rw [Int64.toInt_ofInt_of_le hf.1 hf.2,he])

/-- Finite-word subtraction is total precisely on representable results. -/
theorem checked_sub64_total_iff (a b : Int64) :
    (∃ c, checkedSub64 a b = some c) ↔ fits64 (a.toInt-b.toInt) := by
  constructor
  · rintro ⟨c,hc⟩
    rw [← checked_sub64_some a b c hc]
    exact ⟨Int64.le_toInt c,Int64.toInt_lt c⟩
  · intro h
    rw [checked_sub64_exact,narrow64,if_pos h]
    exact ⟨_,rfl⟩

end AxiomInfer.Numerics

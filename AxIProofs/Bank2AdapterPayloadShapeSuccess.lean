import AxiomInfer.Execution.FiniteBatch
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution

def bank2ReadGradient (t : NumericalTape (Array ℚ)) (key : TapeKey) (input : Array ℚ) (d : Nat) : Option (Array ℚ) :=
  if input.size = d then (lookupTape t key input).bind (fun v => if v.size = d then some v else none) else none

theorem bank2_adapter_payload_shape_success (t : NumericalTape (Array ℚ)) (key : TapeKey) (input : Array ℚ) (d : Nat) (out : Array ℚ)
    (h : bank2ReadGradient t key input d = some out) : t.key = key ∧ t.input = input ∧ out.size = d ∧ input.size = d := by
  unfold bank2ReadGradient at h
  split at h
  next hd =>
    cases he : lookupTape t key input with
    | none => simp [he] at h
    | some v =>
      rw [he] at h
      change (if v.size = d then some v else none) = some out at h
      split at h
      next hs =>
        obtain ⟨hk,hi,_⟩ := lookup_tape_sound t key input v he
        have hv := Option.some.inj h
        exact ⟨hk,hi,hv ▸ hs,hd⟩
      next => contradiction
  next => contradiction

end AxiomInfer.Execution

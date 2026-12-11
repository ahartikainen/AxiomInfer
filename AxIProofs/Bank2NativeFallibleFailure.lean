import Mathlib.Data.Option.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer



theorem bank2_native_fallible_failure {S T U : Type*} (f : S → Option T) (g : T → Option U) (x : S) :
    (f x).bind g = none ↔ f x = none ∨ ∃ y, f x = some y ∧ g y = none := by
  cases f x <;> simp

end AxiomInfer

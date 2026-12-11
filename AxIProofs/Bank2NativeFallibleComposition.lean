import Mathlib.Data.Option.Basic
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer



theorem bank2_native_fallible_composition {S T U : Type*} (f : S → Option T) (g : T → Option U) (x : S) (z : U) :
    (f x).bind g = some z ↔ ∃ y, f x = some y ∧ g y = some z := by
  cases f x <;> simp

end AxiomInfer

import AxiomInfer.Execution.BoundedRandom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.Execution



theorem bank_pack_pair_exact_iff (radix high low : Nat) (w : UInt64) : packPair radix high low = some w ↔
    low < radix ∧ w.toNat = high*radix+low := by
  constructor
  · exact pack_pair_value radix high low w
  · rintro ⟨hl, hw⟩
    have hf : high*radix+low < 2^64 := by rw [← hw]; exact w.toFin.isLt
    unfold packPair
    have hc : low < radix ∧ high*radix+low < 2^64 := ⟨hl,hf⟩
    rw [ite_eq_left hc]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hf, hw]

end AxiomInfer.Execution

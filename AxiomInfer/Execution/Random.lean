import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Execution

/-- Logical random addresses are independent of device, worker, scheduling,
and precision. An actual PRNG must implement a separate stream contract. -/
structure DrawAddress where
  run : Nat
  chain : Nat
  transition : Nat
  purpose : Nat
  draw : Nat
  deriving DecidableEq, Repr

def address (run chain transition purpose draw : Nat) : DrawAddress :=
  ⟨run, chain, transition, purpose, draw⟩

theorem different_chains_distinct {run c1 c2 t1 t2 p1 p2 d1 d2 : Nat}
    (h : c1 ≠ c2) : address run c1 t1 p1 d1 ≠ address run c2 t2 p2 d2 := by
  intro he
  exact h (congrArg DrawAddress.chain he)

theorem different_transitions_distinct {run c1 c2 t1 t2 p1 p2 d1 d2 : Nat}
    (h : t1 ≠ t2) : address run c1 t1 p1 d1 ≠ address run c2 t2 p2 d2 := by
  intro he
  exact h (congrArg DrawAddress.transition he)

theorem different_purposes_distinct {run c1 c2 t1 t2 p1 p2 d1 d2 : Nat}
    (h : p1 ≠ p2) : address run c1 t1 p1 d1 ≠ address run c2 t2 p2 d2 := by
  intro he
  exact h (congrArg DrawAddress.purpose he)

theorem different_draws_distinct {run c1 c2 t1 t2 p1 p2 d1 d2 : Nat}
    (h : d1 ≠ d2) : address run c1 t1 p1 d1 ≠ address run c2 t2 p2 d2 := by
  intro he
  exact h (congrArg DrawAddress.draw he)

/-- Ideal randomness is deliberately an input. An injection of addresses is
not a proof of independence of pseudorandom numbers. -/
abbrev RandomSource (R : Type*) := DrawAddress → R

end AxiomInfer.Execution

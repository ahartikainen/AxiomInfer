import AxiomInfer.Core.Model
import AxiomInfer.Numerics.Precision

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Execution

inductive Backend where
  | cpuSerial | cpuParallel | gpuParallel | hybrid
  deriving DecidableEq, Repr, Inhabited

inductive DerivativeOrder where
  | primal | gradient | hessianVector | hessian | metricDerivative
  deriving DecidableEq, Repr

/-- Keys identify a concrete immutable input evaluation and its ownership.
Generation changes invalidate an earlier tape. The native implementation
must prove its key is bound to the actual model/data/position, not merely
a convenient counter or hash. -/
structure TapeKey where
  run : Nat
  chain : Nat
  evaluation : Nat
  modelRevision : Nat
  inputRevision : Nat
  generation : Nat
  backend : Backend
  device : Nat
  precision : Numerics.Precision
  order : DerivativeOrder
  deriving DecidableEq, Repr

structure Tape (d : Nat) where
  key : TapeKey
  position : Vec d
  value : ℝ
  gradient : Vec d

/-- Read-only use also requires equality of the actual input, not just of
its generation ID. No proof of a native tape cache is assumed. -/
def Reusable {d : Nat} (t : Tape d) (key : TapeKey) (q : Vec d) : Prop :=
  t.key = key ∧ t.position = q

def Certified {d : Nat} (model : Model d) (t : Tape d) : Prop :=
  t.value = model.logDensity t.position ∧ GradientAt model t.position t.gradient

theorem different_chain_not_reusable {d : Nat} (t : Tape d)
    (key : TapeKey) (q : Vec d) (h : t.key.chain ≠ key.chain) :
    Not (Reusable t key q) := by
  intro hr
  exact h (congrArg TapeKey.chain hr.1)

theorem stale_generation_not_reusable {d : Nat} (t : Tape d)
    (key : TapeKey) (q : Vec d) (h : t.key.generation ≠ key.generation) :
    Not (Reusable t key q) := by
  intro hr
  exact h (congrArg TapeKey.generation hr.1)

theorem changed_position_not_reusable {d : Nat} (t : Tape d)
    (key : TapeKey) (q : Vec d) (h : t.position ≠ q) : Not (Reusable t key q) := by
  intro hr
  exact h hr.2

theorem changed_precision_not_reusable {d : Nat} (t : Tape d)
    (key : TapeKey) (q : Vec d) (h : t.key.precision ≠ key.precision) :
    Not (Reusable t key q) := by
  intro hr
  exact h (congrArg TapeKey.precision hr.1)

theorem certified_reuse {d : Nat} (model : Model d) (t : Tape d)
    (key : TapeKey) (q : Vec d) (hc : Certified model t) (hr : Reusable t key q) :
    t.value = model.logDensity q ∧ GradientAt model q t.gradient := by
  rw [← hr.2]
  exact hc

end AxiomInfer.Execution

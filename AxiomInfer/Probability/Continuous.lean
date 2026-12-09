import Mathlib.Probability.Kernel.Invariance

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Continuous

open MeasureTheory ProbabilityTheory

/-- The actual continuous-state target, not a discretized substitute. -/
structure Target (S : Type*) [MeasurableSpace S] where
  measure : Measure S
  normalized : IsProbabilityMeasure measure

/-- An MCMC kernel may be valid without being reversible. -/
def Preserves {S : Type*} [MeasurableSpace S] (target : Target S)
    (K : Kernel S S) : Prop := K.Invariant target.measure

/-- Reuse Mathlib's measure-theoretic result. The individual sampler must
prove the premises for its actual transition, rather than assume them. -/
theorem reversible_preserves {S : Type*} [MeasurableSpace S]
    (target : Target S) (K : Kernel S S) [IsMarkovKernel K]
    (h : K.IsReversible target.measure) : Preserves target K :=
  h.invariant

theorem compose_preserves {S : Type*} [MeasurableSpace S]
    (target : Target S) (K L : Kernel S S)
    (hK : Preserves target K) (hL : Preserves target L) :
    Preserves target (K.comp L) :=
  ProbabilityTheory.Kernel.Invariant.comp hK hL

end AxiomInfer.Continuous

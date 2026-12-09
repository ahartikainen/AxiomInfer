import AxiomInfer.Core.Model
import AxiomInfer.MCMC.HMC.Specification
import AxiomInfer.MCMC.RMHMC.SoftAbs

set_option autoImplicit false

namespace AxiomInfer.RMHMC

/-- Position-dependent metric operations; the provider must prove that solve
and logDet come from the SAME symmetric positive-definite metric. -/
structure MetricOps (d : Nat) where
  solve : Vec d → Vec d → Vec d
  logDet : Vec d → ℝ

noncomputable def energy {d : Nat} (model : Model d) (metric : MetricOps d)
    (z : HMC.Phase (Vec d)) : ℝ :=
  -model.logDensity z.1 + metric.logDet z.1 / 2 + HMC.dot z.2 (metric.solve z.1 z.2) / 2

theorem energy_flip {d : Nat} (model : Model d) (metric : MetricOps d)
    (odd : ∀ q p, metric.solve q (-p) = -metric.solve q p) (z : HMC.Phase (Vec d)) :
    energy model metric (HMC.flip z) = energy model metric z := by
  rcases z with ⟨q, p⟩
  unfold energy HMC.flip HMC.dot
  simp [odd]

end AxiomInfer.RMHMC

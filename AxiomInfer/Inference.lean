import AxiomInfer.Execution.Tape

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer

/-- Initial project targets; names denote planned algorithms, not claims
of an available native implementation. -/
inductive McmcAlgorithm where
  | metropolis | hmc | dynamicMultinomialNuts | softAbsRmhmc
  deriving DecidableEq, Repr

inductive OptimizationAlgorithm where
  | gradientDescent | lbfgs | trustRegionNewtonCg
  deriving DecidableEq, Repr

inductive VariationalAlgorithm where
  | meanFieldGaussian | fullRankGaussian
  deriving DecidableEq, Repr

inductive SmcAlgorithm where
  | annealed | bootstrapParticleFilter
  deriving DecidableEq, Repr

inductive Algorithm where
  | mcmc (algorithm : McmcAlgorithm)
  | optimize (algorithm : OptimizationAlgorithm)
  | variational (algorithm : VariationalAlgorithm)
  | smc (algorithm : SmcAlgorithm)
  deriving DecidableEq, Repr

/-- Minimum AD requirement for the initial named variants. SMC's actual
rejuvenation and VI's model choice impose additional requirements. -/
def Algorithm.minimumAD : Algorithm → Execution.DerivativeOrder
  | .mcmc .metropolis => .primal
  | .mcmc .hmc => .gradient
  | .mcmc .dynamicMultinomialNuts => .gradient
  | .mcmc .softAbsRmhmc => .metricDerivative
  | .optimize .gradientDescent => .gradient
  | .optimize .lbfgs => .gradient
  | .optimize .trustRegionNewtonCg => .hessianVector
  | .variational _ => .gradient
  | .smc _ => .primal

/-- Precision choices are per operation, not a single sampler-wide flag.
These are configurations, not certificates. -/
structure PrecisionPlan where
  primal : Numerics.Precision
  adjoints : Numerics.Precision
  geometry : Numerics.Precision
  reductions : Numerics.Precision
  decisions : Numerics.Precision
  deriving DecidableEq, Repr

structure ExecutionPlan where
  backend : Execution.Backend
  chainsOrParticles : Nat
  workers : Nat
  batchSize : Nat
  precision : PrecisionPlan
  deriving Repr

/-- A certified plan carries the actual obligations as hypotheses. Do not
populate this record merely because a runtime claims to support a device. -/
structure PlanRefinement {State : Type*} (plan : ExecutionPlan)
    (reference native : State → State) : Prop where
  positiveBatch : 0 < plan.batchSize
  positivePopulation : 0 < plan.chainsOrParticles
  positiveWorkers : 0 < plan.workers
  exactRefinement : ∀ s, native s = reference s

theorem plan_refines {State : Type*} {plan : ExecutionPlan}
    {reference native : State → State} (h : PlanRefinement plan reference native)
    (s : State) : native s = reference s := h.exactRefinement s

end AxiomInfer

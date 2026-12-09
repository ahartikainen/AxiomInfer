import AxiomInfer.MCMC.HMC.Specification
import AxiomInfer.MCMC.NUTS.Weights

set_option autoImplicit false

namespace AxiomInfer.NUTS

/-- Exact summary fields used by the generalized U-turn criterion. A future
trajectory builder must prove that rho is the specified sum of momenta,
that the endpoints correspond to the same tree, and that all required
cross-subtree stopping tests are performed. -/
structure TreeSummary (d : Nat) where
  left : HMC.Phase (Vec d)
  right : HMC.Phase (Vec d)
  rho : Vec d
  candidate : HMC.Phase (Vec d)
  mass : ℝ
  depth : Nat
  leapfrogCount : Nat
  stopped : Bool
  divergent : Bool

/-- Generalized no-U-turn boundary test in a constant metric. This is only
one local predicate; it is not the complete dynamic trajectory rule. -/
def UTurn {d : Nat} (velocity : Vec d → Vec d) (tree : TreeSummary d) : Prop :=
  HMC.dot (velocity tree.left.2) tree.rho < 0 ∨
    HMC.dot (velocity tree.right.2) tree.rho < 0

/-- Dynamic sampling must have an explicit computational budget; the
maximum depth is not itself a proof of stationary trajectory selection. -/
structure Config where
  maxDepth : Nat
  maxLeapfrog : Nat
  positiveBudget : 0 < maxLeapfrog

end AxiomInfer.NUTS

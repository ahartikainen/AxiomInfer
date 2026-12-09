import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer

abbrev Vec (d : Nat) := Fin d → ℝ

/-- Real-valued local model interface. A full target additionally needs a
normalizable measurable density and a specified support/base measure. -/
structure Model (d : Nat) where
  logDensity : Vec d → ℝ

/-- Oracle contract at a point. The directional derivative uses the same
coordinate order as the primal model. Not a claim about a native AD engine. -/
def GradientAt {d : Nat} (model : Model d) (q g : Vec d) : Prop :=
  DifferentiableAt ℝ model.logDensity q ∧
    ∀ v : Vec d, (fderiv ℝ model.logDensity q) v = ∑ i, g i * v i

/-- Directional derivative of the gradient; a Hessian-vector product. -/
def HessianVectorAt {d : Nat} (gradient : Vec d → Vec d)
    (q v hv : Vec d) : Prop :=
  DifferentiableAt ℝ gradient q ∧
    (fderiv ℝ gradient q) v = hv

/-- This contract is deliberately conditional, pending AxiomAD refinement. -/
structure GradientOracle {d : Nat} (model : Model d) where
  eval : Vec d → Vec d
  correct : ∀ q, GradientAt model q (eval q)

/-- Directional products obtained from a certified oracle agree with the
mathematical derivative, with no numerical approximation implied. -/
theorem oracle_directional {d : Nat} {model : Model d}
    (oracle : GradientOracle model) (q v : Vec d) :
    (fderiv ℝ model.logDensity q) v = ∑ i, oracle.eval q i * v i :=
  (oracle.correct q).2 v

end AxiomInfer

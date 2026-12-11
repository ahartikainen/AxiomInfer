import AxIProofs.Bank2ProviderGradientTransport
import AxIProofs.Bank2ProviderHvpTransport
import AxIProofs.Bank2ProviderGradientDirectionalError
import AxIProofs.Bank2ProviderHvpDirectionalError
import AxiomInfer.MCMC.HMC.Specification

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Provider

/-- Mathematical adapter boundary for a smooth model. The provider must prove
its own derivative contracts, and the binding to the actual model is an equality
of functions, not an identifier or a claim about a Rust implementation. -/
structure ExactProvider (d : Nat) where
  primal : Vec d → ℝ
  gradient : Vec d → Vec d
  hvp : Vec d → Vec d → Vec d
  gradientCorrect : ∀ q, DifferentiableAt ℝ primal q ∧
    ∀ v : Vec d, (fderiv ℝ primal q) v = ∑ i, gradient q i * v i
  hvpCorrect : ∀ q v, HessianVectorAt gradient q v (hvp q v)

structure BoundProvider {d : Nat} (model : Model d) where
  provider : ExactProvider d
  modelBinding : provider.primal = model.logDensity

/-- Discharge the existing model's exact gradient contract using the checked
bank-02 transport lemma. No extra axiom is added. -/
def BoundProvider.oracle {d : Nat} {model : Model d} (b : BoundProvider model) :
    GradientOracle model :=
  ⟨b.provider.gradient, bank2_provider_gradient_transport model b.provider.primal
    b.provider.gradient b.modelBinding b.provider.gradientCorrect⟩

theorem bound_primal {d : Nat} {model : Model d} (b : BoundProvider model) (q : Vec d) :
    b.provider.primal q = model.logDensity q := congrFun b.modelBinding q

theorem bound_gradient {d : Nat} {model : Model d} (b : BoundProvider model) (q : Vec d) :
    GradientAt model q (b.provider.gradient q) := b.oracle.correct q

theorem bound_hvp {d : Nat} {model : Model d} (b : BoundProvider model) (q v : Vec d) :
    HessianVectorAt b.oracle.eval q v (b.provider.hvp q v) :=
  bank2_provider_hvp_transport b.oracle.eval b.provider.gradient q v (b.provider.hvp q v)
    rfl (b.provider.hvpCorrect q v)

/-- A componentwise gradient error contract implies the correct model's
 directional derivative error bound, including the empty-vector case. -/
theorem bound_gradient_directional_error {d : Nat} {model : Model d} (b : BoundProvider model)
    (q approx v error : Vec d) (he : ∀ i, |approx i - b.oracle.eval q i| ≤ error i) :
    |(∑ i, approx i * v i) - (fderiv ℝ model.logDensity q) v| ≤ ∑ i, error i * |v i| :=
  bank2_provider_gradient_directional_error model q (b.oracle.eval q) approx v error
    (b.oracle.correct q) he

theorem bound_hvp_directional_error {d : Nat} {model : Model d} (b : BoundProvider model)
    (q v approx direction error : Vec d) (he : ∀ i, |approx i - b.provider.hvp q v i| ≤ error i) :
    |(∑ i, approx i * direction i) - (∑ i, ((fderiv ℝ b.oracle.eval q) v) i * direction i)| ≤
      ∑ i, error i * |direction i| :=
  bank2_provider_hvp_directional_error b.oracle.eval q v (b.provider.hvp q v) approx direction
    error (bound_hvp b q v) he

/-- Exact HMC uses the bound provider, not an unrelated gradient function. -/
noncomputable def boundProposal {d : Nat} {model : Model d} (b : BoundProvider model)
    (eps : ℝ) (steps : Nat) (velocity : Vec d → Vec d) (z : HMC.Phase (Vec d)) : HMC.Phase (Vec d) :=
  HMC.trajectoryProposal eps steps b.oracle.eval velocity z

theorem bound_proposal_involutive {d : Nat} {model : Model d} (b : BoundProvider model)
    (eps : ℝ) (steps : Nat) (velocity : Vec d → Vec d) (odd : ∀ p, velocity (-p) = -velocity p)
    (z : HMC.Phase (Vec d)) :
    boundProposal b eps steps velocity (boundProposal b eps steps velocity z) = z :=
  HMC.trajectory_involutive eps steps b.oracle.eval velocity odd z

end AxiomInfer.Provider

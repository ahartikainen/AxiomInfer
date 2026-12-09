import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Variational

/-- Discrete log-coordinate ELBO. Gaussian VI later needs measure-theoretic
integrability and a justified differentiation-under-integral theorem. -/
noncomputable def elbo {I : Type*} [Fintype I] (q logJoint logQ : I → ℝ) : ℝ :=
  ∑ i, q i * (logJoint i - logQ i)

noncomputable def klToPosterior {I : Type*} [Fintype I]
    (q logJoint logQ : I → ℝ) (logEvidence : ℝ) : ℝ :=
  ∑ i, q i * (logQ i - (logJoint i - logEvidence))

/-- Algebraic ELBO identity. To interpret as KL, logQ and logJoint must
correspond to positive densities on the common support and logEvidence
must be the true log normalizer. This does not prove ELBO optimization. -/
theorem elbo_plus_kl {I : Type*} [Fintype I] (q logJoint logQ : I → ℝ)
    (logEvidence : ℝ) (hq : (∑ i, q i) = 1) :
    elbo q logJoint logQ + klToPosterior q logJoint logQ logEvidence = logEvidence := by
  unfold elbo klToPosterior
  rw [← Finset.sum_add_distrib]
  calc
    (∑ i, (q i * (logJoint i - logQ i) + q i * (logQ i - (logJoint i - logEvidence)))) =
        ∑ i, q i * logEvidence := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = logEvidence := by rw [← Finset.sum_mul, hq, one_mul]

/-- A component of the Gaussian reparameterization: deterministic affine
coordinate map. Its pushforward distribution and gradient theorem are open. -/
noncomputable def reparameterize {d : Nat} (mu sigma eps : Fin d → ℝ) : Fin d → ℝ :=
  fun i => mu i + sigma i * eps i

theorem reparameterize_zero_noise {d : Nat} (mu sigma : Fin d → ℝ) :
    reparameterize mu sigma (fun _ => 0) = mu := by
  funext i
  simp [reparameterize]

end AxiomInfer.Variational

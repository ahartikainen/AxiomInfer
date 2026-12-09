import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.SMC

noncomputable def total {I : Type*} [Fintype I] (w : I → ℝ) : ℝ := ∑ i, w i

noncomputable def normalize {I : Type*} [Fintype I] (w : I → ℝ) (i : I) : ℝ :=
  w i / total w

theorem normalize_nonneg {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < total w) (i : I) : 0 ≤ normalize w i :=
  div_nonneg (hw i) (le_of_lt ht)

theorem normalize_sum_one {I : Type*} [Fintype I] (w : I → ℝ)
    (ht : total w ≠ 0) : (∑ i, normalize w i) = 1 := by
  change (∑ i, w i / total w) = 1
  rw [← Finset.sum_div]
  change total w / total w = 1
  exact div_self ht

/-- Categorical resampling expectation under the ideal normalized law. -/
noncomputable def expectation {I : Type*} [Fintype I] (w f : I → ℝ) : ℝ :=
  ∑ i, w i * f i

theorem normalized_expectation {I : Type*} [Fintype I] (w f : I → ℝ) :
    expectation (normalize w) f = expectation w f / total w := by
  unfold expectation
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold normalize
  ring

/-- Reweighting identity for a finite particle population. Proof of the
Feynman-Kac particle estimator, resampling algorithms and normalizing
constant unbiasedness is a later obligation. -/
theorem incremental_weight_identity {I : Type*} [Fintype I] (w g f : I → ℝ) :
    expectation (fun i => w i * g i) f = expectation w (fun i => g i * f i) := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Conditional expectation of the equally weighted average of n ideal
resampled particles, if every draw has the correct categorical marginal.
Independence is not needed for this mean identity; variance needs more. -/
theorem resampled_average_unbiased {n : Nat} (hn : 0 < n) (mu : ℝ)
    (marginalMean : Fin n → ℝ) (h : ∀ i, marginalMean i = mu) :
    (∑ i, marginalMean i) / (n : ℝ) = mu := by
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn0]
  <;> ring

end AxiomInfer.SMC

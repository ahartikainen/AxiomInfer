import AxiomInfer.SMC.Weights
import AxiomInfer.Probability.FiniteKernel

set_option autoImplicit false

namespace AxiomInfer.SMC

/-- Finite-state unnormalized Feynman-Kac step: weight by potential g,
then mutate by the specified Markov kernel. -/
noncomputable def fkStep {S : Type*} [Fintype S] (w g : S → ℝ)
    (K : Finite.Kernel S) (y : S) : ℝ := ∑ x, w x*g x*K.mass x y

theorem fk_step_nonneg {S : Type*} [Fintype S] (w g : S → ℝ) (K : Finite.Kernel S)
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x) (y : S) : 0 ≤ fkStep w g K y :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (hw x) (hg x)) (K.nonneg x y))

theorem fk_step_total {S : Type*} [Fintype S] (w g : S → ℝ) (K : Finite.Kernel S) :
    (∑ y, fkStep w g K y) = ∑ x, w x*g x := by
  unfold fkStep
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum,K.row_sum,mul_one]

/-- Given the conditional mean of normalized offspring after mutation,
undoing the random normalization yields the unnormalized Feynman-Kac law. -/
theorem fk_conditional_mean {S : Type*} [Fintype S] (w g mean : S → ℝ) (K : Finite.Kernel S)
    (z : ℝ) (hz : z ≠ 0) (hm : ∀ y, mean y = fkStep w g K y/z) (y : S) :
    z*mean y = fkStep w g K y := by
  rw [hm]
  field_simp [hz]

/-- Finite histories encode all previous particle randomness. If each
conditional offspring mean has the ideal weighted/mutated marginal,
then the expected unnormalized estimator propagates exactly. This is the
one-step induction identity for evidence unbiasedness, not a proof of
any particular continuous-state or adaptive-tempering implementation. -/
theorem fk_history_step {H S : Type*} [Fintype H] [Fintype S]
    (prob scale factor : H → ℝ) (emp mean : H → S → ℝ) (g : S → ℝ) (K : Finite.Kernel S)
    (hnz : ∀ h, factor h ≠ 0) (hm : ∀ h y, mean h y = fkStep (emp h) g K y/factor h)
    (y : S) :
    (∑ h, prob h*scale h*factor h*mean h y) =
      fkStep (fun x => ∑ h, prob h*scale h*emp h x) g K y := by
  calc
    _ = ∑ h, (prob h*scale h)*fkStep (emp h) g K y := by
      apply Finset.sum_congr rfl
      intro h _
      rw [mul_assoc (prob h*scale h),fk_conditional_mean _ _ _ _ _ (hnz h) (hm h)]
    _ = _ := by
      unfold fkStep
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro h _
      ring

theorem fk_evidence_step {H S : Type*} [Fintype H] [Fintype S]
    (prob scale factor : H → ℝ) (emp mean : H → S → ℝ) (g : S → ℝ) (K : Finite.Kernel S)
    (hnz : ∀ h, factor h ≠ 0) (hm : ∀ h y, mean h y = fkStep (emp h) g K y/factor h)
    (hs : ∀ h, (∑ y, mean h y) = 1) :
    (∑ h, prob h*scale h*factor h) = ∑ x, (∑ h, prob h*scale h*emp h x)*g x := by
  calc
    _ = ∑ h, prob h*scale h*factor h*(∑ y, mean h y) := by simp [hs]
    _ = ∑ y, ∑ h, prob h*scale h*factor h*mean h y := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ y, fkStep (fun x => ∑ h, prob h*scale h*emp h x) g K y := by
      apply Finset.sum_congr rfl
      intro y _
      exact fk_history_step prob scale factor emp mean g K hnz hm y
    _ = _ := fk_step_total _ _ _

end AxiomInfer.SMC

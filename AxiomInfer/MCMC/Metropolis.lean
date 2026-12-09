import AxiomInfer.Probability.FiniteKernel

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Finite

/-- Acceptance given forward and reverse probability fluxes. The convention
at zero forward flux is immaterial to stationary mass flow. -/
noncomputable def acceptance (a b : ℝ) : ℝ :=
  if a = 0 then 0 else min 1 (b / a)

theorem acceptance_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ acceptance a b := by
  unfold acceptance
  split
  next => exact le_rfl
  next => exact le_min (by norm_num) (div_nonneg hb ha)

theorem acceptance_le_one (a b : ℝ) : acceptance a b ≤ 1 := by
  unfold acceptance
  split
  next => norm_num
  next => exact min_le_left _ _

theorem accepted_flux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * acceptance a b = min a b := by
  by_cases hz : a = 0
  · subst a
    simp [acceptance, min_eq_left hb]
  · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    rw [acceptance, if_neg hz]
    by_cases h : b ≤ a
    · have hratio : b / a ≤ 1 := (div_le_iff₀ hp).2 (by simpa using h)
      rw [min_eq_right hratio, min_eq_right h]
      field_simp [hz]
      <;> ring
    · have hab : a ≤ b := le_of_lt (lt_of_not_ge h)
      have hratio : 1 ≤ b / a := (le_div_iff₀ hp).2 (by simpa using hab)
      rw [min_eq_left hratio, min_eq_left hab, mul_one]

theorem accepted_flux_symmetric {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * acceptance a b = b * acceptance b a := by
  rw [accepted_flux ha hb, accepted_flux hb ha, min_comm]

noncomputable def offDiag {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (Q : Kernel S) (x y : S) : ℝ :=
  if x = y then 0 else Q.mass x y * acceptance (w x * Q.mass x y) (w y * Q.mass y x)

theorem offDiag_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (Q : Kernel S) (x y : S) :
    0 ≤ offDiag w Q x y := by
  unfold offDiag
  split
  next => exact le_rfl
  next =>
    exact mul_nonneg (Q.nonneg x y)
      (acceptance_nonneg (mul_nonneg (hw x) (Q.nonneg x y))
        (mul_nonneg (hw y) (Q.nonneg y x)))

theorem offDiag_le_proposal {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (Q : Kernel S) (x y : S) : offDiag w Q x y ≤ Q.mass x y := by
  unfold offDiag
  split
  next => exact Q.nonneg x y
  next => calc
    _ ≤ Q.mass x y * 1 := mul_le_mul_of_nonneg_left (acceptance_le_one _ _) (Q.nonneg x y)
    _ = Q.mass x y := mul_one _

theorem offDiag_sum_le_one {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (Q : Kernel S) (x : S) : (∑ y, offDiag w Q x y) ≤ 1 := by
  calc
    (∑ y, offDiag w Q x y) ≤ ∑ y, Q.mass x y := by
      exact Finset.sum_le_sum (fun y _ => offDiag_le_proposal w Q x y)
    _ = 1 := Q.row_sum x

/-- Rejected proposals and proposals of the current state both contribute to
holding mass. No assumption of symmetric proposals or positive target at
all states is made. -/
noncomputable def metropolis {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (Q : Kernel S) : Kernel S where
  mass x y := offDiag w Q x y + if x = y then 1 - (∑ z, offDiag w Q x z) else 0
  nonneg x y := by
    apply add_nonneg (offDiag_nonneg w hw Q x y)
    split
    next => exact sub_nonneg.mpr (offDiag_sum_le_one w Q x)
    next => exact le_rfl
  row_sum x := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

theorem metropolis_balance {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (Q : Kernel S) :
    DetailedBalance w (metropolis w hw Q) := by
  intro x y
  by_cases h : x = y
  · subst y
    rfl
  · change w x * (offDiag w Q x y + (if x = y then _ else 0)) =
      w y * (offDiag w Q y x + (if y = x then _ else 0))
    simp only [offDiag, if_neg h, if_neg (Ne.symm h), add_zero, ← mul_assoc]
    exact accepted_flux_symmetric (mul_nonneg (hw x) (Q.nonneg x y))
      (mul_nonneg (hw y) (Q.nonneg y x))

theorem metropolis_invariant {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (Q : Kernel S) :
    Invariant w (metropolis w hw Q) :=
  balance_implies_invariant w _ (metropolis_balance w hw Q)

end AxiomInfer.Finite

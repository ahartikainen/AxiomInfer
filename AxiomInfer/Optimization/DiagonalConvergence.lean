import AxiomInfer.Optimization.CertifiedRun
import Mathlib.Algebra.Order.Ring.Abs

set_option autoImplicit false
namespace AxiomInfer.Optimization

/-- Exact rational reference gradient descent for a diagonal quadratic.
The model is 1/2 sum_i a_i (x_i - center_i)^2. This is a complete
concrete convergence certificate, not a general L-BFGS rate theorem. -/
def diagonalStep {d : Nat} (rate : ℚ) (a center x : QPoint d) : QPoint d :=
  fun i => x i-rate*a i*(x i-center i)

def diagonalRun {d : Nat} (rate : ℚ) (a center : QPoint d) : Nat → QPoint d → QPoint d
  | 0,x => x
  | k+1,x => diagonalStep rate a center (diagonalRun rate a center k x)

theorem diagonal_step_center {d : Nat} (rate : ℚ) (a center : QPoint d) :
    diagonalStep rate a center center = center := by
  funext i
  simp [diagonalStep]

theorem diagonal_run_formula {d : Nat} (rate : ℚ) (a center x : QPoint d) (k : Nat) (i : Fin d) :
    diagonalRun rate a center k x i-center i = (1-rate*a i)^k*(x i-center i) := by
  induction k with
  | zero => simp [diagonalRun]
  | succ k ih =>
    rw [diagonalRun,diagonalStep,pow_succ]
    calc
      _ = (1-rate*a i)*(diagonalRun rate a center k x i-center i) := by ring
      _ = _ := by rw [ih]; ring

theorem diagonal_run_error {d : Nat} (rate rho : ℚ) (a center x : QPoint d) (k : Nat)
    (hr : 0 ≤ rho) (hc : ∀ i, |1-rate*a i| ≤ rho) (i : Fin d) :
    |diagonalRun rate a center k x i-center i| ≤ rho^k*|x i-center i| := by
  rw [diagonal_run_formula,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i) k) (abs_nonneg _)

def diagonalObjective {d : Nat} (a center x : QPoint d) : ℚ :=
  (∑ i,a i*(x i-center i)^2)/2

theorem diagonal_objective_nonneg {d : Nat} (a center x : QPoint d) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ diagonalObjective a center x := by
  unfold diagonalObjective
  exact div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))) (by norm_num)

theorem diagonal_center_optimal {d : Nat} (a center x : QPoint d) (ha : ∀ i, 0 ≤ a i) :
    diagonalObjective a center center ≤ diagonalObjective a center x := by
  have h := diagonal_objective_nonneg a center x ha
  simpa [diagonalObjective] using h

theorem diagonal_run_objective {d : Nat} (rate rho : ℚ) (a center x : QPoint d) (k : Nat)
    (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ rho) (hc : ∀ i, |1-rate*a i| ≤ rho) :
    diagonalObjective a center (diagonalRun rate a center k x) ≤ rho^(2*k)*diagonalObjective a center x := by
  unfold diagonalObjective
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  have he := diagonal_run_error rate rho a center x k hr hc i
  have hh : 0 ≤ rho^k*|x i-center i| := mul_nonneg (pow_nonneg hr _) (abs_nonneg _)
  have hs : |diagonalRun rate a center k x i-center i|^2 ≤ (rho^k*|x i-center i|)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,sq_abs,← pow_mul,Nat.mul_comm k 2] at hs
  calc
    _ ≤ a i*(rho^(2*k)*(x i-center i)^2) := mul_le_mul_of_nonneg_left hs (ha i)
    _ = _ := by ring

/-- An executable finite-run certificate for the requested parameter
accuracy. Exact rationals are used, so no binary floating point claim
is implicit. -/
def diagonalAccuracy {d : Nat} (rate rho tol : ℚ) (a center x : QPoint d) (k : Nat) : Bool :=
  decide (0 ≤ rho ∧ rho < 1 ∧ 0 ≤ tol ∧ (∀ i, |1-rate*a i| ≤ rho) ∧
    (∀ i, rho^k*|x i-center i| ≤ tol))

theorem diagonal_accuracy_sound {d : Nat} (rate rho tol : ℚ) (a center x : QPoint d) (k : Nat)
    (h : diagonalAccuracy rate rho tol a center x k = true) :
    ∀ i, |diagonalRun rate a center k x i-center i| ≤ tol := by
  have hh : 0 ≤ rho ∧ rho < 1 ∧ 0 ≤ tol ∧ (∀ i, |1-rate*a i| ≤ rho) ∧
    (∀ i, rho^k*|x i-center i| ≤ tol) := of_decide_eq_true h
  intro i
  exact le_trans (diagonal_run_error rate rho a center x k hh.1 hh.2.2.2.1 i) (hh.2.2.2.2 i)

end AxiomInfer.Optimization

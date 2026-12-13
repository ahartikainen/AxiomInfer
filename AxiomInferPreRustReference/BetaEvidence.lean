import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace AxiomInfer.PreRustReference
open MeasureTheory

/-- Exact rational integral of x^a (1-x)^b on [0,1]. This small reference
uses the elementary recurrence; it does not approximate a continuous law by
point samples. Exponents are natural (positive integer beta parameters). -/
def betaMoment (a : Nat) : Nat → ℚ
  | 0 => 1/((a : ℚ)+1)
  | b+1 => betaMoment a b-betaMoment (a+1) b

theorem beta_integrand_continuous (a b : Nat) :
    Continuous (fun x : ℝ => x^a*(1-x)^b) := by fun_prop

theorem beta_moment_integral (a b : Nat) :
    (betaMoment a b : ℝ) = ∫ x in (0 : ℝ)..1, x^a*(1-x)^b := by
  induction b generalizing a with
  | zero =>
    simp [betaMoment,integral_pow]
  | succ b ih =>
    rw [betaMoment,Rat.cast_sub,ih a,ih (a+1),← intervalIntegral.integral_sub
      ((beta_integrand_continuous a b).intervalIntegrable 0 1)
      ((beta_integrand_continuous (a+1) b).intervalIntegrable 0 1)]
    congr 1
    funext x
    rw [pow_succ, pow_succ (1-x)]
    ring

theorem beta_moment_positive (a b : Nat) : 0 < betaMoment a b := by
  have hp : (0 : ℝ) < betaMoment a b := by
    rw [beta_moment_integral]
    apply intervalIntegral.integral_pos (by norm_num) (beta_integrand_continuous a b).continuousOn
    · intro x hx
      exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    · refine ⟨1/2, by norm_num, ?_⟩
      positivity
  exact_mod_cast hp

/-- The state stores exponents (alpha-1,beta-1) and the evidence of the
ordered observation sequence, not a binomial count probability. -/
structure BetaState where
  successes : Nat
  failures : Nat
  evidence : ℚ
  deriving DecidableEq, Repr

def BetaState.observe (s : BetaState) (y : Bool) : BetaState :=
  let a := s.successes + if y then 1 else 0
  let b := s.failures + if y then 0 else 1
  ⟨a,b,s.evidence*betaMoment a b/betaMoment s.successes s.failures⟩

def BetaState.run (s : BetaState) (ys : List Bool) : BetaState := ys.foldl BetaState.observe s

def BetaState.mean (s : BetaState) : ℚ := betaMoment (s.successes+1) s.failures/betaMoment s.successes s.failures

def BetaState.variance (s : BetaState) : ℚ :=
  betaMoment (s.successes+2) s.failures/betaMoment s.successes s.failures-s.mean^2

theorem beta_observe_normalizer (s : BetaState) (y : Bool) :
    (s.observe y).evidence = s.evidence*betaMoment (s.observe y).successes (s.observe y).failures /
      betaMoment s.successes s.failures := by rfl

theorem beta_observe_positive (s : BetaState) (y : Bool) (hs : 0 < s.evidence) :
    0 < (s.observe y).evidence := by
  rw [beta_observe_normalizer]
  exact div_pos (mul_pos hs (beta_moment_positive _ _)) (beta_moment_positive _ _)

theorem beta_run_normalizer (s : BetaState) (ys : List Bool) :
    (s.run ys).evidence = s.evidence*betaMoment (s.run ys).successes (s.run ys).failures /
      betaMoment s.successes s.failures := by
  induction ys generalizing s with
  | nil =>
    simp only [BetaState.run,List.foldl_nil]
    field_simp [ne_of_gt (beta_moment_positive s.successes s.failures)]
  | cons y ys ih =>
    change ((s.observe y).run ys).evidence = _
    rw [ih,beta_observe_normalizer]
    field_simp [ne_of_gt (beta_moment_positive s.successes s.failures),
      ne_of_gt (beta_moment_positive (s.observe y).successes (s.observe y).failures)]
    rfl

theorem beta_run_append (s : BetaState) (xs ys : List Bool) :
    s.run (xs++ys) = (s.run xs).run ys := by simp [BetaState.run,List.foldl_append]

theorem beta_run_counts (s : BetaState) (ys : List Bool) :
    (s.run ys).successes = s.successes + (ys.filter id).length ∧
    (s.run ys).failures = s.failures + (ys.filter (! ·)).length := by
  induction ys generalizing s with
  | nil => simp [BetaState.run]
  | cons y ys ih =>
    have h := ih (s.observe y)
    cases y <;> simpa [BetaState.run,BetaState.observe,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- The rational evidence is the ratio of actual continuous normalizers. -/
theorem beta_run_continuous_evidence (s : BetaState) (ys : List Bool) :
    ((s.run ys).evidence : ℝ) = (s.evidence : ℝ) *
      (∫ x in (0 : ℝ)..1, x^(s.run ys).successes*(1-x)^(s.run ys).failures) /
      (∫ x in (0 : ℝ)..1, x^s.successes*(1-x)^s.failures) := by
  rw [beta_run_normalizer,Rat.cast_div,Rat.cast_mul,beta_moment_integral,beta_moment_integral]

theorem beta_mean_continuous (s : BetaState) :
    (s.mean : ℝ) = (∫ x in (0 : ℝ)..1, x*(x^s.successes*(1-x)^s.failures)) /
      (∫ x in (0 : ℝ)..1, x^s.successes*(1-x)^s.failures) := by
  rw [BetaState.mean,Rat.cast_div,beta_moment_integral,beta_moment_integral]
  congr 1
  congr 1
  funext x
  rw [pow_succ]
  ring

theorem beta_variance_continuous (s : BetaState) :
    (s.variance : ℝ) = (∫ x in (0 : ℝ)..1, x^2*(x^s.successes*(1-x)^s.failures)) /
      (∫ x in (0 : ℝ)..1, x^s.successes*(1-x)^s.failures) - (s.mean : ℝ)^2 := by
  rw [BetaState.variance,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,beta_moment_integral,beta_moment_integral]
  congr 1
  congr 1
  congr 1
  funext x
  rw [pow_add]
  ring

end AxiomInfer.PreRustReference

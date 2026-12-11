import AxiomInferRoundTripProvider.Certificate

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

/-- An exact finite generalized-leapfrog trajectory, without a global
root-uniqueness assumption or a claim that arbitrary branch selection is
measurable or volume preserving. -/
inductive LocalSignedRun {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ) :
    Nat → Phase (Vec d) → Phase (Vec d) → Prop where
  | nil (z : Phase (Vec d)) : LocalSignedRun force velocity eps 0 z z
  | cons {n : Nat} {z y : Phase (Vec d)} (s : LocalStep force velocity eps z)
      (rest : LocalSignedRun force velocity eps n s.output y) : LocalSignedRun force velocity eps (n+1) z y

/-- Append a certified exact step to the end of a trajectory. -/
theorem local_signed_run_snoc {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    {n : Nat} {z y : Phase (Vec d)} (h : LocalSignedRun force velocity eps n z y)
    (s : LocalStep force velocity eps y) : LocalSignedRun force velocity eps (n+1) z s.output := by
  induction h with
  | nil z => exact .cons s (.nil s.output)
  | cons t rest ih => exact .cons t (ih s)

/-- A trace of exact steps each with a certified inverse step. This is
strictly a witness relation, not a global branch policy. -/
inductive MatchedLocalRun {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ) :
    Nat → Phase (Vec d) → Phase (Vec d) → Prop where
  | nil (z : Phase (Vec d)) : MatchedLocalRun force velocity eps 0 z z
  | cons {n : Nat} {z y : Phase (Vec d)} (s : LocalStep force velocity eps z)
      (t : LocalStep force velocity (-eps) s.output) (back : t.output = z)
      (rest : MatchedLocalRun force velocity eps n s.output y) : MatchedLocalRun force velocity eps (n+1) z y

/-- Compose exact forward witnesses. -/
theorem matched_local_run_forward {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    {n : Nat} {z y : Phase (Vec d)} (h : MatchedLocalRun force velocity eps n z y) :
    LocalSignedRun force velocity eps n z y := by
  induction h with
  | nil z => exact .nil z
  | cons s _ _ _ ih => exact .cons s ih

/-- Reverse the exact trace in reverse order, not the order of its
forward execution. The stored witnesses suffice for the exact inverse;
a new numerical solve on a different enclosure is not asserted to pass. -/
theorem matched_local_run_backward {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    {n : Nat} {z y : Phase (Vec d)} (h : MatchedLocalRun force velocity eps n z y) :
    LocalSignedRun force velocity (-eps) n y z := by
  induction h with
  | nil z => exact .nil z
  | cons _ t back _ ih => exact back ▸ local_signed_run_snoc ih t

end AxiomInfer.Provider

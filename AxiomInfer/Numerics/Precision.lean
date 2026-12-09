import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.Numerics

inductive Precision where
  | binary32 | binary64 | binary128
  deriving DecidableEq, Repr, Inhabited

def Precision.significandBits : Precision → Nat
  | .binary32 => 24
  | .binary64 => 53
  | .binary128 => 113

/-- Ideal enclosure of a real quantity; a future numerical backend must
prove it actually supplies this enclosure. -/
structure Enclosure where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

def Contains (a : Enclosure) (x : ℝ) : Prop := a.lo ≤ x ∧ x ≤ a.hi

inductive Decision where
  | accept | reject | ambiguous
  deriving DecidableEq, Repr

/-- Compare log(u) and the log acceptance threshold using certified bounds.
An ambiguous comparison requires refinement with the SAME random draw. -/
noncomputable def compare (lhs rhs : Enclosure) : Decision :=
  if lhs.hi ≤ rhs.lo then .accept
  else if rhs.hi < lhs.lo then .reject
  else .ambiguous

theorem accept_sound {lhs rhs : Enclosure} {x y : ℝ}
    (hx : Contains lhs x) (hy : Contains rhs y) (h : compare lhs rhs = .accept) : x ≤ y := by
  unfold compare at h
  split at h
  next hab => exact le_trans hx.2 (le_trans hab hy.1)
  next hab => split at h <;> contradiction

theorem reject_sound {lhs rhs : Enclosure} {x y : ℝ}
    (hx : Contains lhs x) (hy : Contains rhs y) (h : compare lhs rhs = .reject) : y < x := by
  unfold compare at h
  split at h
  next => contradiction
  next =>
    split at h
    next hba => exact lt_of_le_of_lt hy.2 (lt_of_lt_of_le hba hx.1)
    next => contradiction

/-- Enclosure of a subtraction with possibly different rounding budgets. -/
noncomputable def subtract (a b : Enclosure) : Enclosure where
  lo := a.lo - b.hi
  hi := a.hi - b.lo
  ordered := sub_le_sub a.ordered b.ordered

theorem subtract_sound {a b : Enclosure} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (subtract a b) (x-y) := by
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- Clamping the log MH ratio above by zero preserves the enclosure. -/
noncomputable def clampLogRatio (a : Enclosure) : Enclosure where
  lo := min 0 a.lo
  hi := min 0 a.hi
  ordered := min_le_min le_rfl a.ordered

theorem clamp_sound {a : Enclosure} {x : ℝ} (hx : Contains a x) :
    Contains (clampLogRatio a) (min 0 x) :=
  ⟨min_le_min le_rfl hx.1, min_le_min le_rfl hx.2⟩

end AxiomInfer.Numerics

import AxiomInfer.MCMC.RMHMC.AutomaticRoot
import AxiomInfer.MCMC.RMHMC.PartialGuardFinish
import AxiomInfer.MCMC.HMC.IntervalTransition

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

/-- Identify the forward roots with the fixed branch, then require the
momentum-flipped reverse input to use that same policy. The negative
half momentum and old position must fit its uniqueness regions too. -/
def policyBoxStep {d : Nat} (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d)))
    (K D : BoxVec d) (O : Phase (BoxVec d) → Option Bool)
    (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) :=
  if O a = some true then do
    let r ← S a
    if boxSubset r.1 K = true ∧ boxSubset r.2.1 D = true ∧
        O (boxFlip r.2) = some true ∧ boxSubset (fun i => (r.1 i).neg) K = true ∧
        boxSubset a.1 D = true then some r.2 else none
  else none

/-- Fixed-length composition; each step reuses the same mathematical
policy. No check on approximate endpoint equality is needed. -/
def policyBoxRun {d : Nat} (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d)))
    (K D : BoxVec d) (O : Phase (BoxVec d) → Option Bool) :
    Nat → Phase (BoxVec d) → Option (Phase (BoxVec d))
  | 0,a => some a
  | n+1,a => do
    let prev ← policyBoxRun S K D O n a
    policyBoxStep S K D O prev

/-- Outer none = unresolved; inner none = mathematically proved exclusion.
This conservative version recognizes initial-domain exclusion only; later
failures are unresolved, not a hold. Zero steps still propose a flip. -/
def policyBoxProbe {d : Nat} (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d)))
    (K D : BoxVec d) (O : Phase (BoxVec d) → Option Bool) (n : Nat) (a : Phase (BoxVec d)) :
    Option (Option (Phase (BoxVec d))) :=
  if n ≠ 0 ∧ O a = some false then some none else
    (policyBoxRun S K D O n a).map (fun r => some (boxFlip r))

def policyBoxTransition {d : Nat} (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d)))
    (K D : BoxVec d) (O : Phase (BoxVec d) → Option Bool) (E : Phase (BoxVec d) → Option RatInterval)
    (n : Nat) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  partialGuardedFinish E a u (policyBoxProbe S K D O n a)

theorem policy_box_transition_unresolved {d : Nat}
    (S : Phase (BoxVec d) → Option (BoxVec d × Phase (BoxVec d))) (K D : BoxVec d)
    (O : Phase (BoxVec d) → Option Bool) (E : Phase (BoxVec d) → Option RatInterval)
    (n : Nat) (a : Phase (BoxVec d)) (u : RatInterval) (h : policyBoxProbe S K D O n a = none) :
    policyBoxTransition S K D O E n a u = none := by simp [policyBoxTransition,h,partialGuardedFinish]

end AxiomInfer.Provider

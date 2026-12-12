import AxIRootProvider.Plan

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

/-- The extra interior test is stricter than the usual closed-box
contraction certificate. Boundary equality cannot define a stable chart. -/
def strictImageCheck {d : Nat} (p : RootPlan d) : Bool :=
  decide (∀ i, (p.domain i).lo < (p.image i).lo ∧ (p.image i).hi < (p.domain i).hi)

def makeStrictAutomaticPlan {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (iterations : Nat)
    (domain : BoxVec d) : Option (RootPlan d) := do
  let p ← makeAutomaticPlan B J iterations domain
  if strictImageCheck p then some p else none

theorem make_strict_automatic_plan_checked {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (iterations : Nat)
    (domain : BoxVec d) (p : RootPlan d) (h : makeStrictAutomaticPlan B J iterations domain = some p) :
    makeAutomaticPlan B J iterations domain = some p ∧ strictImageCheck p = true := by
  unfold makeStrictAutomaticPlan at h
  cases hp : makeAutomaticPlan B J iterations domain with
  | none => simp [hp] at h
  | some plan =>
    by_cases hs : strictImageCheck plan = true
    · have he : plan = p := by simpa [hp,hs] using h
      subst p
      exact ⟨rfl,hs⟩
    · simp [hp,hs] at h

theorem automatic_plan_domain {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (iterations : Nat)
    (domain : BoxVec d) (p : RootPlan d) (h : makeAutomaticPlan B J iterations domain = some p) :
    p.domain = domain := by
  unfold makeAutomaticPlan at h
  cases hi : B domain with
  | none => simp [hi] at h
  | some image =>
    cases hj : J domain with
    | none => simp [hi,hj] at h
    | some jac =>
      by_cases hc : localContractCheck domain image jac (automaticContraction jac) = true
      · simp [hi,hj,hc] at h
        rw [← h]
      · simp [hi,hj,hc] at h

/-- Uniform plans enclose the equations for *all* phase points in the
admission box and all half momenta in the selected kick domain. No
state-dependent Picard midpoint or caller-supplied contraction is used. -/
def automaticUniformPlans {d : Nat} (bits : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d))
    (Jk Jd : BoxVec d → BoxVec d → BoxVec d → Option (Fin d → Fin d → RatInterval))
    (iterations : Nat) (admission : Phase (BoxVec d)) (K D : BoxVec d) : Option (RootPlan d × RootPlan d) := do
  let k ← makeStrictAutomaticPlan (boxKickMap bits eps F admission.1 admission.2)
    (Jk admission.1 admission.2) iterations K
  let t ← makeStrictAutomaticPlan (boxDriftMap bits eps V admission.1 k.domain)
    (Jd admission.1 k.domain) iterations D
  return (k,t)

/-- The first success is selected at initialization, never within a chain.
The returned plan domains, not the list of candidates, define the policy. -/
def searchAutomaticUniformPlans {d : Nat} (bits : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d))
    (Jk Jd : BoxVec d → BoxVec d → BoxVec d → Option (Fin d → Fin d → RatInterval))
    (iterations : Nat) (admission : Phase (BoxVec d)) : List (BoxVec d × BoxVec d) → Option (RootPlan d × RootPlan d)
  | [] => none
  | (K,D)::rest => match automaticUniformPlans bits eps F V Jk Jd iterations admission K D with
    | some plans => some plans
    | none => searchAutomaticUniformPlans bits eps F V Jk Jd iterations admission rest

theorem search_automatic_uniform_plans_sound {d : Nat} (bits : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d))
    (Jk Jd : BoxVec d → BoxVec d → BoxVec d → Option (Fin d → Fin d → RatInterval))
    (iterations : Nat) (admission : Phase (BoxVec d)) (cs : List (BoxVec d × BoxVec d)) (plans : RootPlan d × RootPlan d)
    (h : searchAutomaticUniformPlans bits eps F V Jk Jd iterations admission cs = some plans) :
    ∃ c ∈ cs, automaticUniformPlans bits eps F V Jk Jd iterations admission c.1 c.2 = some plans := by
  induction cs with
  | nil => simp [searchAutomaticUniformPlans] at h
  | cons c rest ih =>
    rcases c with ⟨K,D⟩
    cases hp : automaticUniformPlans bits eps F V Jk Jd iterations admission K D with
    | none =>
      obtain ⟨c,hc,he⟩ := ih (by simpa [searchAutomaticUniformPlans,hp] using h)
      exact ⟨c,List.mem_cons_of_mem _ hc,he⟩
    | some p =>
      have he : p = plans := by simpa [searchAutomaticUniformPlans,hp] using h
      exact ⟨(K,D),List.mem_cons_self,he ▸ hp⟩

end AxiomInfer.Provider

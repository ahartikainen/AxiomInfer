import AxiomInfer.MCMC.RMHMC.AutomaticRoot

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.Numerics AxiomInfer.HMC AxiomInfer.RMHMC

/-- Exact rational maximum of the row sums (zero for the empty matrix). -/
def automaticContraction {d : Nat} (J : Fin d → Fin d → RatInterval) : ℚ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0,h⟩,Finset.mem_univ _⟩ (jacobianRowBound J)
  else 0

/-- Image, Jacobian and contraction are evaluated, not supplied by the
caller. The same checker as the manual certified Picard solver is used. -/
def makeAutomaticPlan {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (iterations : Nat)
    (domain : BoxVec d) : Option (RootPlan d) := do
  let image ← B domain
  let jac ← J domain
  let c := automaticContraction jac
  if localContractCheck domain image jac c then
    some ⟨domain,image,jac,c,iterations⟩ else none

theorem make_automatic_plan_sound {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (iterations : Nat) (domain : BoxVec d) (p : RootPlan d)
    (h : makeAutomaticPlan B J iterations domain = some p) :
    p.Valid F ∧ localContractCheck p.domain p.image p.jacobian p.contraction = true := by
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
        exact ⟨⟨D,fun x hx => hB _ _ _ ((root_domain_mem _ _).mp hx) hi,fun x _ => hd x,
          fun x hx => hJ _ _ _ ((root_domain_mem _ _).mp hx) hj⟩,hc⟩
      · simp [hi,hj,hc] at h

/-- Expand a candidate region symmetrically in rational arithmetic. -/
def expandRootDomain {d : Nat} (seed : BoxVec d) (radius : ℚ) : BoxVec d :=
  fun i => (seed i).add ⟨-|radius|,|radius|,by linarith [abs_nonneg radius]⟩

/-- Bounded search. A candidate with a valid plan but failed Picard
iteration is not accepted; the next radius is tried instead. -/
def tryAutomaticRoot {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (iterations : Nat)
    (domain : BoxVec d) : Option (RootPlan d × BoxVec d) := do
  let p ← makeAutomaticPlan B J iterations domain
  let out ← runRootPlan p B
  return (p,out)

def searchAutomaticRoot {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (iterations : Nat)
    (seed : BoxVec d) : List ℚ → Option (RootPlan d × BoxVec d)
  | [] => none
  | radius :: rest =>
    if radius < 0 then searchAutomaticRoot B J iterations seed rest
    else match tryAutomaticRoot B J iterations (expandRootDomain seed radius) with
      | some out => some out
      | none => searchAutomaticRoot B J iterations seed rest

theorem try_automatic_root_sound {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (iterations : Nat) (domain : BoxVec d) (p : RootPlan d) (out : BoxVec d)
    (h : tryAutomaticRoot B J iterations domain = some (p,out)) :
    (∃! y : {x // x ∈ rootDomain p.domain}, F y.val = y.val ∧ boxContains out y.val) := by
  unfold tryAutomaticRoot at h
  cases hp : makeAutomaticPlan B J iterations domain with
  | none => simp [hp] at h
  | some plan =>
    cases ho : runRootPlan plan B with
    | none => simp [hp,ho] at h
    | some result =>
      simp [hp,ho] at h
      obtain ⟨rfl,rfl⟩ := h
      exact run_root_plan_sound plan F B (make_automatic_plan_sound F D B J hB hJ hd iterations domain plan hp).1 hB result ho

theorem search_automatic_root_sound {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (iterations : Nat) (seed : BoxVec d) (radii : List ℚ) (p : RootPlan d) (out : BoxVec d)
    (h : searchAutomaticRoot B J iterations seed radii = some (p,out)) :
    ∃! y : {x // x ∈ rootDomain p.domain}, F y.val = y.val ∧ boxContains out y.val := by
  induction radii with
  | nil => simp [searchAutomaticRoot] at h
  | cons radius rest ih =>
    by_cases hn : radius < 0
    · exact ih (by simpa [searchAutomaticRoot,hn] using h)
    · cases hc : tryAutomaticRoot B J iterations (expandRootDomain seed radius) with
      | none => exact ih (by simpa [searchAutomaticRoot,hn,hc] using h)
      | some result =>
        have he : result = (p,out) := Option.some.inj (by simpa [searchAutomaticRoot,hn,hc] using h)
        exact try_automatic_root_sound F D B J hB hJ hd iterations _ p out (he ▸ hc)

end AxiomInfer.Provider

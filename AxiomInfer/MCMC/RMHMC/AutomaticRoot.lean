import AxiomInfer.MCMC.RMHMC.CertifiedLocalStep

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC

structure RootCandidate (d : Nat) where
  domain : BoxVec d
  contraction : ℚ
  iterations : Nat

/-- Construct the image and Jacobian certificates on the candidate's
whole domain. No manually supplied image is accepted without the oracle. -/
def makeRootPlan {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (c : RootCandidate d) : Option (RootPlan d) := do
  let image ← B c.domain
  let jac ← J c.domain
  if localContractCheck c.domain image jac c.contraction then
    some ⟨c.domain,image,jac,c.contraction,c.iterations⟩ else none

def ImageOracle {d : Nat} (F : Vec d → Vec d) (B : BoxVec d → Option (BoxVec d)) : Prop :=
  ∀ a b x, boxContains a x → B a = some b → boxContains b (F x)

def JacobianOracle {d : Nat} (D : Vec d → Vec d →L[ℝ] Vec d)
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) : Prop :=
  ∀ a b x, boxContains a x → J a = some b → ∀ i j, Contains (b i j).real (D x (Pi.single j (1 : ℝ)) i)

theorem make_root_plan_sound {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (c : RootCandidate d) (plan : RootPlan d) (h : makeRootPlan B J c = some plan) :
    plan.Valid F ∧ localContractCheck plan.domain plan.image plan.jacobian plan.contraction = true := by
  unfold makeRootPlan at h
  cases hi : B c.domain with
  | none => simp [hi] at h
  | some image =>
    cases hj : J c.domain with
    | none => simp [hi,hj] at h
    | some jac =>
      by_cases hc : localContractCheck c.domain image jac c.contraction = true
      · simp [hi,hj,hc] at h
        rw [← h]
        exact ⟨⟨D,fun x hx => hB _ _ _ ((root_domain_mem _ _).mp hx) hi,fun x _ => hd x,
          fun x hx => hJ _ _ _ ((root_domain_mem _ _).mp hx) hj⟩,hc⟩
      · simp [hi,hj,hc] at h

def searchRootPlan {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) : List (RootCandidate d) → Option (RootPlan d)
  | [] => none
  | c::rest => match makeRootPlan B J c with
    | some p => some p
    | none => searchRootPlan B J rest

theorem search_root_plan_member {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (cs : List (RootCandidate d)) (p : RootPlan d)
    (h : searchRootPlan B J cs = some p) : ∃ c ∈ cs, makeRootPlan B J c = some p := by
  induction cs with
  | nil => simp [searchRootPlan] at h
  | cons c rest ih =>
    cases hc : makeRootPlan B J c with
    | none =>
      obtain ⟨a,ha,hr⟩ := ih (by simpa [searchRootPlan,hc] using h)
      exact ⟨a,List.mem_cons_of_mem _ ha,hr⟩
    | some plan =>
      have he : plan = p := Option.some.inj (by simpa [searchRootPlan,hc] using h)
      exact ⟨c,List.mem_cons_self,by simpa [he] using hc⟩

theorem search_root_plan_sound {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (cs : List (RootCandidate d)) (p : RootPlan d) (h : searchRootPlan B J cs = some p) :
    p.Valid F ∧ localContractCheck p.domain p.image p.jacobian p.contraction = true := by
  obtain ⟨c,_,hc⟩ := search_root_plan_member B J cs p h
  exact make_root_plan_sound F D B J hB hJ hd c p hc

/-- A candidate search followed by certified bounded Picard iteration. -/
def automaticRoot {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (cs : List (RootCandidate d)) : Option (RootPlan d × BoxVec d) := do
  let p ← searchRootPlan B J cs
  let out ← runRootPlan p B
  return (p,out)

theorem automatic_root_sound {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (cs : List (RootCandidate d)) (p : RootPlan d) (out : BoxVec d) (h : automaticRoot B J cs = some (p,out)) :
    ∃! y : {x // x ∈ rootDomain p.domain}, F y.val = y.val ∧ boxContains out y.val := by
  unfold automaticRoot at h
  cases hp : searchRootPlan B J cs with
  | none => simp [hp] at h
  | some plan =>
    cases ho : runRootPlan plan B with
    | none => simp [hp,ho] at h
    | some result =>
      simp [hp,ho] at h
      obtain ⟨rfl,rfl⟩ := h
      exact run_root_plan_sound plan F B (search_root_plan_sound F D B J hB hJ hd cs plan hp).1 hB result ho

/-- A numerical whole-box inclusion is a stronger check than a residual
comparison of two midpoints. Used to match the forward roots against the
reverse uniqueness domains. -/
def boxSubset {d : Nat} (a b : BoxVec d) : Bool :=
  decide (∀ i, (b i).lo ≤ (a i).lo ∧ (a i).hi ≤ (b i).hi)

theorem box_subset_sound {d : Nat} (a b : BoxVec d) (x : Vec d) (h : boxSubset a b = true) (hx : boxContains a x) :
    x ∈ rootDomain b := by
  have hh : ∀ i, (b i).lo ≤ (a i).lo ∧ (a i).hi ≤ (b i).hi := of_decide_eq_true h
  apply (root_domain_mem _ _).mpr
  intro i
  exact ⟨(by exact_mod_cast (hh i).1 : ((b i).lo : ℝ) ≤ (a i).lo).trans (hx i).1,
    (hx i).2.trans (by exact_mod_cast (hh i).2 : ((a i).hi : ℝ) ≤ (b i).hi)⟩

def reverseDomainCheck {d : Nat} (forwardHalf originalPosition : BoxVec d) (reverseKick reverseDrift : RootPlan d) : Bool :=
  boxSubset forwardHalf reverseKick.domain && boxSubset originalPosition reverseDrift.domain &&
    localContractCheck reverseKick.domain reverseKick.image reverseKick.jacobian reverseKick.contraction &&
    localContractCheck reverseDrift.domain reverseDrift.image reverseDrift.jacobian reverseDrift.contraction

/-- Sound local reverse-branch validator for the actual implicit equations.
The reverse solution must itself have been constructed in the checked
plans. This does not assume global uniqueness or claim volume preservation
of an arbitrary state-dependent branch-selection policy. -/
theorem reverse_domain_check_sound {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ} {z : Phase (Vec d)}
    (s : LocalStep force velocity eps z) (t : LocalStep force velocity (-eps) s.output)
    (half original : BoxVec d) (kp dp : RootPlan d) (hh : boxContains half s.half) (hq : boxContains original z.1)
    (htk : t.half ∈ rootDomain kp.domain) (htd : t.position ∈ rootDomain dp.domain)
    (hk : kp.Valid (kickMap force (-eps) s.output.1 s.output.2))
    (hd : dp.Valid (driftMap velocity (-eps) s.position s.half))
    (h : reverseDomainCheck half original kp dp = true) : t.output = z := by
  have hr := Bool.and_eq_true_iff.mp h
  have hr2 := Bool.and_eq_true_iff.mp hr.1
  have hr3 := Bool.and_eq_true_iff.mp hr2.1
  have hk1 := box_subset_sound half kp.domain s.half hr3.1 hh
  have hd1 := box_subset_sound original dp.domain z.1 hr3.2 hq
  obtain ⟨Dk,hki,hkd,hkj⟩ := hk
  obtain ⟨Dd,hdi,hdd,hdj⟩ := hd
  exact local_step_reverse s t _ _ hk1 htk hd1 htd
    (local_unique_from_certificate _ _ _ _ _ Dk hr2.2 hki hkd hkj)
    (local_unique_from_certificate _ _ _ _ _ Dd hr.2 hdi hdd hdj)

end AxiomInfer.RMHMC

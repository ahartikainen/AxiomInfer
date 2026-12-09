import AxiomInfer.MCMC.RMHMC.BranchConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

/-- The arithmetic budget can change, but neither the phase admission box
nor either root region changes during execution. This constructor checks
whole-domain images and Jacobians before returning a pair of plans. -/
def uniformRootPlans {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (domain : Phase (BoxVec d)) (c : FixedBranchPlan d) : Option (RootPlan d × RootPlan d) := do
  let k ← makeRootPlan (boxKickMap p eps F domain.1 domain.2) (Jk domain.1 domain.2) c.kick
  let t ← makeRootPlan (boxDriftMap p eps V domain.1 c.kick.domain) (Jd domain.1 c.kick.domain) c.drift
  if strictRootCheck k && strictRootCheck t then some (k,t) else none

/-- The checked Jacobian data must refer to the actual derivative of the
root variable. The two blocks are supplied by the differentiable model;
no assumption of numerical finite differencing is used. -/
def KickBlockOracle {d : Nat} {force velocity : Vec d → Vec d → Vec d} (eps : ℝ)
    (blocks : ∀ q r, LocalHamiltonianBlocks force velocity q r) (J : BoxJacobian d) : Prop :=
  ∀ a b c q p r out, boxContains a q → boxContains b p → boxContains c r →
    J a b c = some out → ∀ i j,
      Contains (out i j).real (((-(eps/2)) • (blocks q r).B) (Pi.single j (1 : ℝ)) i)

def DriftBlockOracle {d : Nat} {force velocity : Vec d → Vec d → Vec d} (eps : ℝ)
    (blocks : ∀ q r, LocalHamiltonianBlocks force velocity q r) (J : BoxJacobian d) : Prop :=
  ∀ a b c q r Q out, boxContains a q → boxContains b r → boxContains c Q →
    J a b c = some out → ∀ i j,
      Contains (out i j).real (((eps/2) • (blocks Q r).Bt) (Pi.single j (1 : ℝ)) i)

theorem make_root_plan_domain {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (c : RootCandidate d) (plan : RootPlan d)
    (h : makeRootPlan B J c = some plan) : plan.domain = c.domain := by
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
      · simp [hi,hj,hc] at h

/-- Extract the checked uniform certificate from a successful plan search.
Every phase point in the admitted box and every possible intermediate
momentum in the fixed kick region is covered. -/
theorem uniform_root_plans_sound {d : Nat} (p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d)
    (blocks : ∀ q r, LocalHamiltonianBlocks force velocity q r)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V)
    (hJk : KickBlockOracle (eps : ℝ) blocks Jk) (hJd : DriftBlockOracle (eps : ℝ) blocks Jd)
    (domain : Phase (BoxVec d)) (c : FixedBranchPlan d) (plans : RootPlan d × RootPlan d)
    (ho : uniformRootPlans p eps F V Jk Jd domain c = some plans) :
    ∃ b : StableBranch force velocity (eps : ℝ), b.admitted = phaseDomain domain ∧
      b.kickRegion = rootDomain c.kick.domain ∧ b.driftRegion = rootDomain c.drift.domain := by
  unfold uniformRootPlans at ho
  cases hk : makeRootPlan (boxKickMap p eps F domain.1 domain.2) (Jk domain.1 domain.2) c.kick with
  | none => simp [hk] at ho
  | some k =>
    cases hd : makeRootPlan (boxDriftMap p eps V domain.1 c.kick.domain) (Jd domain.1 c.kick.domain) c.drift with
    | none => simp [hk,hd] at ho
    | some t =>
      by_cases hs : (strictRootCheck k && strictRootCheck t) = true
      · have hkdom := make_root_plan_domain _ _ _ _ hk
        have hddom := make_root_plan_domain _ _ _ _ hd
        let cert : UniformBranchCertificate force velocity (eps : ℝ) := {
          admitted := phaseDomain domain
          measurableAdmitted := phase_domain_measurable domain
          kick := k
          drift := t
          strictKick := (Bool.and_eq_true_iff.mp hs).1
          strictDrift := (Bool.and_eq_true_iff.mp hs).2
          kickValid := by
            intro z hz
            have h := (phase_domain_mem _ _).mp hz
            exact (make_root_plan_sound (kickMap force (eps : ℝ) z.1 z.2)
              (fun r => (-(eps/2 : ℝ)) • (blocks z.1 r).B) _ _
              (fun a out x hx he => box_kick_map_sound p eps force F hF domain.1 domain.2 a out z.1 z.2 x h.1 h.2 hx he)
              (fun a out x hx he => hJk _ _ _ _ _ _ _ h.1 h.2 hx he)
              (fun r => kick_root_derivative force velocity (eps : ℝ) z.1 z.2 r (blocks z.1 r)) c.kick k hk).1
          driftValid := by
            intro z hz r hr
            have h := (phase_domain_mem _ _).mp hz
            have hr' := (root_domain_mem _ _).mp (hkdom ▸ hr)
            exact (make_root_plan_sound (driftMap velocity (eps : ℝ) z.1 r)
              (fun Q => ((eps : ℝ)/2) • (blocks Q r).Bt) _ _
              (fun a out x hx he => box_drift_map_sound p eps velocity V hV domain.1 c.kick.domain a out z.1 r x h.1 hr' hx he)
              (fun a out x hx he => hJd _ _ _ _ _ _ _ h.1 hr' hx he)
              (fun Q => drift_root_derivative force velocity (eps : ℝ) z.1 r Q (blocks Q r)) c.drift t hd).1
          blocks := blocks }
        exact ⟨cert.toStableBranch,rfl,congrArg rootDomain hkdom,congrArg rootDomain hddom⟩
      · simp [hk,hd] at ho
        exact (hs (Bool.and_eq_true_iff.mpr ho.1)).elim

/-- A finite candidate search is an initialization operation. It must not
be rerun as an adaptive branch selector inside a Markov transition. -/
def searchUniformBranch {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (domain : Phase (BoxVec d)) : List (FixedBranchPlan d) → Option (FixedBranchPlan d)
  | [] => none
  | c::cs => if (uniformRootPlans p eps F V Jk Jd domain c).isSome then some c
      else searchUniformBranch p eps F V Jk Jd domain cs

theorem search_uniform_branch_sound {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (domain : Phase (BoxVec d)) (cs : List (FixedBranchPlan d)) (c : FixedBranchPlan d)
    (h : searchUniformBranch p eps F V Jk Jd domain cs = some c) :
    c ∈ cs ∧ ∃ plans, uniformRootPlans p eps F V Jk Jd domain c = some plans := by
  induction cs with
  | nil => simp [searchUniformBranch] at h
  | cons a rest ih =>
    cases he : uniformRootPlans p eps F V Jk Jd domain a with
    | none =>
      obtain ⟨hm,hp⟩ := ih (by simpa [searchUniformBranch,he] using h)
      exact ⟨List.mem_cons_of_mem _ hm,hp⟩
    | some plans =>
      have ha : a = c := by simpa [searchUniformBranch,he] using h
      subst c
      exact ⟨List.mem_cons_self,⟨plans,he⟩⟩

end AxiomInfer.RMHMC

import AxiomInferStableProvider.Plans
import AxiomInfer.MCMC.RMHMC.BranchConstruction
import AxiomInfer.MCMC.RMHMC.AutomaticTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

theorem strict_automatic_plan_valid {d : Nat} (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (iterations : Nat) (domain : BoxVec d) (p : RootPlan d)
    (h : makeStrictAutomaticPlan B J iterations domain = some p) :
    p.Valid F ∧ strictRootCheck p = true := by
  obtain ⟨hp,hs⟩ := make_strict_automatic_plan_checked B J iterations domain p h
  obtain ⟨hv,hc⟩ := make_automatic_plan_sound F D B J hB hJ hd iterations domain p hp
  exact ⟨hv,Bool.and_eq_true_iff.mpr ⟨hc,hs⟩⟩

/-- Derive the exact stable branch from whole-domain automatic plans.
The remaining model-level obligations are the local Hamiltonian derivative
blocks; no existence, interior, root selector or contraction is assumed. -/
theorem automatic_uniform_plans_sound {d : Nat} (bits : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d)
    (blocks : ∀ q r, LocalHamiltonianBlocks force velocity q r)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : RootJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V)
    (hJk : AutomaticJacobianValid (kickMap force (eps : ℝ)) Jk)
    (hJd : AutomaticJacobianValid (driftMap velocity (eps : ℝ)) Jd)
    (iterations : Nat) (admission : Phase (BoxVec d)) (K D : BoxVec d) (plans : RootPlan d × RootPlan d)
    (ho : automaticUniformPlans bits eps F V Jk Jd iterations admission K D = some plans) :
    ∃ b : StableBranch force velocity (eps : ℝ), b.admitted = phaseDomain admission ∧
      b.kickRegion = rootDomain plans.1.domain ∧ b.driftRegion = rootDomain plans.2.domain := by
  unfold automaticUniformPlans at ho
  cases hk : makeStrictAutomaticPlan (boxKickMap bits eps F admission.1 admission.2)
      (Jk admission.1 admission.2) iterations K with
  | none => simp [hk] at ho
  | some k =>
    cases ht : makeStrictAutomaticPlan (boxDriftMap bits eps V admission.1 k.domain)
        (Jd admission.1 k.domain) iterations D with
    | none => simp [hk,ht] at ho
    | some t =>
      have he : (k,t) = plans := by simpa [hk,ht] using ho
      subst plans
      have hvk : ∀ z ∈ phaseDomain admission, k.Valid (kickMap force (eps : ℝ) z.1 z.2) ∧ strictRootCheck k = true := by
        intro z hz
        have ha := (phase_domain_mem _ _).mp hz
        obtain ⟨J,hJ,hbound⟩ := hJk admission.1 admission.2 z.1 z.2 ha.1 ha.2
        exact strict_automatic_plan_valid _ J _ _
          (fun a out x hx h => box_kick_map_sound bits eps force F hF admission.1 admission.2 a out z.1 z.2 x ha.1 ha.2 hx h)
          hbound hJ iterations K k hk
      have hvt : ∀ z ∈ phaseDomain admission, ∀ r ∈ rootDomain k.domain,
          t.Valid (driftMap velocity (eps : ℝ) z.1 r) ∧ strictRootCheck t = true := by
        intro z hz r hr
        have ha := (phase_domain_mem _ _).mp hz
        have hb := (root_domain_mem _ _).mp hr
        obtain ⟨J,hJ,hbound⟩ := hJd admission.1 k.domain z.1 r ha.1 hb
        exact strict_automatic_plan_valid _ J _ _
          (fun a out x hx h => box_drift_map_sound bits eps velocity V hV admission.1 k.domain a out z.1 r x ha.1 hb hx h)
          hbound hJ iterations D t ht
      -- Strictness follows from the numerical checks themselves, including
      -- the degenerate zero-dimensional case; no nonempty-domain witness.
      obtain ⟨hka,hks⟩ := make_strict_automatic_plan_checked _ _ _ _ _ hk
      obtain ⟨hta,hts⟩ := make_strict_automatic_plan_checked _ _ _ _ _ ht
      have hc : ∀ (B : BoxVec d → Option (BoxVec d)) (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
          (a : BoxVec d) (p : RootPlan d), makeAutomaticPlan B J iterations a = some p →
          localContractCheck p.domain p.image p.jacobian p.contraction = true := by
        intro B J a p h
        unfold makeAutomaticPlan at h
        cases hi : B a with
        | none => simp [hi] at h
        | some image =>
          cases hj : J a with
          | none => simp [hi,hj] at h
          | some jac =>
            by_cases hc : localContractCheck a image jac (automaticContraction jac) = true
            · simp [hi,hj,hc] at h
              rw [← h]
              exact hc
            · simp [hi,hj,hc] at h
      let cert : UniformBranchCertificate force velocity (eps : ℝ) := {
        admitted := phaseDomain admission
        measurableAdmitted := phase_domain_measurable admission
        kick := k
        drift := t
        strictKick := Bool.and_eq_true_iff.mpr ⟨hc _ _ _ _ hka,hks⟩
        strictDrift := Bool.and_eq_true_iff.mpr ⟨hc _ _ _ _ hta,hts⟩
        kickValid := fun z hz => (hvk z hz).1
        driftValid := fun z hz r hr => (hvt z hz r hr).1
        blocks := blocks }
      exact ⟨cert.toStableBranch,rfl,rfl,rfl⟩

end AxiomInfer.Provider
